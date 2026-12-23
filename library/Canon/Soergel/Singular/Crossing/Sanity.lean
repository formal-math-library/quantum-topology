import Canon.Lemmas.Checks.Soergel.CrossingUniqueness
import Canon.Lemmas.FurtherTheory.SingularSoergel.UnitCrossing
import Canon.Lemmas.Soergel.Singular.SquarePoint
import Canon.Soergel.Singular.Crossing
import Mathlib.Data.Rat.Defs

/-!
# Tests for the complexes of a crossing

The places of the units of the terms, the two actions, and the differentials: none vanishes,
and for all colours they are given on one element of every term and are, up to a scalar for every
term, the only maps of their degrees.
-/

namespace Soergel.CrossingSanity

open Polynomial Singular FurtherTheory.SingularSoergel

noncomputable section

variable (k : Type) [CommRing k] (a b : ℕ)

/-- The unit of the term `M_i`. -/
def gen (i : Fin (min a b + 1)) : CrossingModule k a b := Pi.single i 1

theorem generator_mem_placedPiece_iff [Nontrivial k] (σ c : Fin (min a b + 1) → ℤ)
    (i : Fin (min a b + 1)) (p h : ℤ) :
    gen k a b i ∈ Internal.placedPiece σ c (fun i => squarePiece k a b i) p h ↔
      p = -c i ∧ h = σ i := by
  have hn := nontrivial_squareRing (k := k) (a := a) (b := b) (i := (i : ℕ))
    (by omega) (by omega)
  constructor
  · intro hm
    obtain ⟨h1, h2⟩ := Internal.mem_placedPiece.mp hm i
    have hh : h = σ i := by
      by_contra hne
      exact one_ne_zero (α := SquareRing k a b i) (by simpa [gen] using h2 hne)
    refine ⟨?_, hh⟩
    by_contra hne
    refine one_ne_zero (α := SquareRing k a b i) ?_
    have hd := ((isInternal_squarePiece k a b i (by omega) (by omega)).submodule_iSupIndep
      |>.pairwiseDisjoint (show p + c i ≠ 0 by omega))
    exact Submodule.disjoint_def.mp hd 1 (by simpa [gen] using h1 hh)
      SetLike.GradedOne.one_mem
  · rintro ⟨rfl, rfl⟩
    have h := Internal.single_mem_placedPiece (σ := σ) (c := c)
      (Q := fun i : Fin (min a b + 1) => squarePiece k a b i) (i := i) (a := 0)
      (x := (1 : SquareRing k a b i)) SetLike.GradedOne.one_mem
    rwa [zero_sub] at h

/-- In a positive crossing the unit of `M_i` lies in internal degree `i ^ 2 + i - a b` and
homological degree `-i`, and in no other bidegree. -/
theorem positive_generator_mem_iff [Nontrivial k] (i : Fin (min a b + 1)) (p h : ℤ) :
    gen k a b i ∈ (positiveCrossing k a b).piece p h ↔
      p = (i : ℤ) * i + i - a * b ∧ h = -(i : ℤ) := by
  refine (generator_mem_placedPiece_iff k a b _ _ i p h).trans ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩

/-- In a negative crossing the unit of `M_i` lies in internal degree `i ^ 2 - i - a b` and
homological degree `i`, and in no other bidegree. -/
theorem negative_generator_mem_iff [Nontrivial k] (i : Fin (min a b + 1)) (p h : ℤ) :
    gen k a b i ∈ (negativeCrossing k a b).piece p h ↔
      p = (i : ℤ) * i - i - a * b ∧ h = (i : ℤ) := by
  refine (generator_mem_placedPiece_iff k a b _ _ i p h).trans ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, h2⟩

/-- The bidegrees of the units for two strands of colour two: `-4`, `-2` and `2` in
homological degrees `0`, `-1` and `-2` for a positive crossing, and `-4`, `-4` and `-2` in
homological degrees `0`, `1` and `2` for a negative one. -/
theorem gen_degrees_two_two :
    (gen ℚ 2 2 0 ∈ (positiveCrossing ℚ 2 2).piece (-4) 0 ∧
      gen ℚ 2 2 1 ∈ (positiveCrossing ℚ 2 2).piece (-2) (-1) ∧
      gen ℚ 2 2 2 ∈ (positiveCrossing ℚ 2 2).piece 2 (-2)) ∧
    gen ℚ 2 2 0 ∈ (negativeCrossing ℚ 2 2).piece (-4) 0 ∧
      gen ℚ 2 2 1 ∈ (negativeCrossing ℚ 2 2).piece (-4) 1 ∧
      gen ℚ 2 2 2 ∈ (negativeCrossing ℚ 2 2).piece (-2) 2 :=
  ⟨⟨(positive_generator_mem_iff ℚ 2 2 _ _ _).mpr (by decide),
    (positive_generator_mem_iff ℚ 2 2 _ _ _).mpr (by decide),
    (positive_generator_mem_iff ℚ 2 2 _ _ _).mpr (by decide)⟩,
    (negative_generator_mem_iff ℚ 2 2 _ _ _).mpr (by decide),
    (negative_generator_mem_iff ℚ 2 2 _ _ _).mpr (by decide),
    (negative_generator_mem_iff ℚ 2 2 _ _ _).mpr (by decide)⟩

/-- A positive crossing has nothing in positive homological degree, a negative one nothing in
negative homological degree. -/
theorem one_sided (p h : ℤ) (m : CrossingModule k a b) :
    (0 < h → m ∈ (positiveCrossing k a b).piece p h → m = 0) ∧
      (h < 0 → m ∈ (negativeCrossing k a b).piece p h → m = 0) := by
  refine ⟨fun hh hm => funext fun i => ?_, fun hh hm => funext fun i => ?_⟩
  · exact (Internal.mem_placedPiece.mp hm i).2 (by omega)
  · exact (Internal.mem_placedPiece.mp hm i).2 (by omega)

/-- The first left block is the union of the common alphabet and the rest of the left one, the
second the left one of size `b`; on the right the roles of `a` and `b` are exchanged. -/
theorem actions (i : Fin (min a b + 1)) (m : CrossingModule k a b) (r : Fin a) (s : Fin b) :
    (positiveCrossing k a b).xl (.inl r) m i =
        (squarePoly k a b i .common * squarePoly k a b i .leftFirst).coeff r * m i ∧
      (positiveCrossing k a b).xl (.inr s) m i =
        (squarePoly k a b i .leftSecond).coeff s * m i ∧
      (negativeCrossing k a b).xr (.inl s) m i =
        (squarePoly k a b i .common * squarePoly k a b i .rightFirst).coeff s * m i ∧
      (negativeCrossing k a b).xr (.inr r) m i =
        (squarePoly k a b i .rightSecond).coeff r * m i :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Both complexes have the same actions. -/
theorem actions_agree (x : Fin a ⊕ Fin b) (y : Fin b ⊕ Fin a) (m : CrossingModule k a b) :
    (positiveCrossing k a b).xl x m = (negativeCrossing k a b).xl x m ∧
      (positiveCrossing k a b).xr y m = (negativeCrossing k a b).xr y m :=
  ⟨rfl, rfl⟩

/-- With one colour zero there is one term and no differential. -/
theorem crossing_zero_colour (m : CrossingModule k 0 b) (i : Fin (min 0 b + 1)) :
    (positiveCrossing k 0 b).d m i = 0 ∧ (negativeCrossing k 0 b).d m i = 0 := by
  have hlast : i = Fin.last _ := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
  have hzero : i = 0 := Fin.ext (by have := i.2; simp only [Fin.val_zero]; omega)
  refine ⟨?_, ?_⟩
  · rw [hlast]
    exact positiveD_last k 0 b m
  · rw [hzero]
    exact negativeD_zero k 0 b m

theorem pairWeight_values :
    List.map (pairWeight 2 1) [Sum.inl 0, Sum.inl 1, Sum.inr 0] = [4, 2, 2] ∧
      List.map (pairWeight 1 2) [Sum.inl 0, Sum.inr 0, Sum.inr 1] = [2, 4, 2] := by
  decide

/-- Every differential of a positive crossing is non-zero on the unit. -/
theorem positive_d_ne_zero [Nontrivial k] (j : Fin (min a b)) :
    (positiveCrossing k a b).d (gen k a b j.succ) ≠ (0 : CrossingModule k a b) := by
  intro h
  have h' : positiveD k a b (gen k a b j.succ) j.castSucc = 0 := congrFun h j.castSucc
  rw [positiveD_castSucc, gen, Pi.single_eq_same] at h'
  exact squareDown_one_ne_zero (k := k) (a := a) (b := b) (i := (j : ℕ)) (by omega) (by omega) h'

/-- In a positive crossing the unit of `M_(i+1)` goes to the top coefficient of the remainder of
the polynomial of the second right block by that of the rest of the first left one. -/
theorem positive_d_gen (j : Fin (min a b)) :
    (positiveCrossing k a b).d (gen k a b j.succ) = (Pi.single j.castSucc
      ((squarePoly k a b j .rightSecond %ₘ squarePoly k a b j .leftFirst).coeff (a - j - 1)) :
        CrossingModule k a b) := by
  refine funext fun i => ?_
  change positiveD k a b _ i = _
  induction i using Fin.lastCases with
  | last => rw [positiveD_last, Pi.single_eq_of_ne (Fin.castSucc_lt_last j).ne']
  | cast l =>
    rw [positiveD_castSucc]
    obtain rfl | h := eq_or_ne l j
    · rw [gen, Pi.single_eq_same, Pi.single_eq_same]
      exact squareDown_one _ _
    · rw [gen, Pi.single_eq_of_ne (fun h' => h (Fin.succ_injective _ h')), map_zero,
        Pi.single_eq_of_ne (fun h' => h (Fin.castSucc_injective _ h'))]

/-- In a negative crossing the constant coefficient of the polynomial of the common alphabet of
`M_i` goes to the unit of `M_(i+1)`. -/
theorem negative_d_coeff_zero (j : Fin (min a b)) :
    (negativeCrossing k a b).d (Pi.single j.castSucc
      ((squarePoly k a b j .common).coeff 0) : CrossingModule k a b) = gen k a b j.succ := by
  refine funext fun i => ?_
  change negativeD k a b _ i = _
  induction i using Fin.cases with
  | zero => rw [negativeD_zero, gen, Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm]
  | succ l =>
    rw [negativeD_succ]
    obtain rfl | h := eq_or_ne l j
    · rw [gen, Pi.single_eq_same, Pi.single_eq_same]
      exact squareUp_coeff_zero _ _
    · rw [gen, Pi.single_eq_of_ne (fun h' => h (Fin.castSucc_injective _ h')), map_zero,
        Pi.single_eq_of_ne (fun h' => h (Fin.succ_injective _ h'))]

/-- Every differential of a negative crossing is non-zero. -/
theorem negative_d_ne_zero [Nontrivial k] (j : Fin (min a b)) :
    ∃ x : SquareRing k a b j.castSucc,
      (negativeCrossing k a b).d (Pi.single j.castSucc x : CrossingModule k a b) ≠
        (0 : CrossingModule k a b) := by
  have hn := nontrivial_squareRing (k := k) (a := a) (b := b) (i := (j : ℕ) + 1)
    (by omega) (by omega)
  refine ⟨(squarePoly k a b j .common).coeff 0, fun h =>
    one_ne_zero (α := SquareRing k a b ((j : ℕ) + 1)) ?_⟩
  have h' := congrFun ((negative_d_coeff_zero k a b j).symm.trans h) j.succ
  rwa [gen, Pi.single_eq_same] at h'

/-- A strand of colour one crosses one of colour `a` positively: the unit of `M_1` goes to the
difference of the variables of the two ends of the strand of colour one. -/
theorem positive_d_colour_one (j : Fin (min a 1)) :
    (positiveCrossing k a 1).d (gen k a 1 j.succ) =
      ((positiveCrossing k a 1).xl (.inr 0) (gen k a 1 j.castSucc) : CrossingModule k a 1) -
        (positiveCrossing k a 1).xr (.inl 0) (gen k a 1 j.castSucc) :=
  positiveD_single_succ j

/-- A strand of colour one crosses one of colour `a` negatively: the unit of `M_0` goes to that
of `M_1`. -/
theorem negative_d_colour_one (j : Fin (min a 1)) :
    (negativeCrossing k a 1).d (gen k a 1 j.castSucc) = gen k a 1 j.succ :=
  negativeD_single_castSucc j

/-- The differential of a positive crossing on the sum of the terms. -/
def posD : CrossingModule k a b →ₗ[k] CrossingModule k a b := (positiveCrossing k a b).d

/-- The differential of a negative crossing on the sum of the terms. -/
def negD : CrossingModule k a b →ₗ[k] CrossingModule k a b := (negativeCrossing k a b).d

/-- For a strand of colour one the differentials of the two complexes compose to the difference of
the variables of its two ends. -/
theorem posD_add_negD (m : CrossingModule k a 1) :
    posD k a 1 (negD k a 1 m) + negD k a 1 (posD k a 1 m) =
      (positiveCrossing k a 1).xl (.inr 0) m - (positiveCrossing k a 1).xr (.inl 0) m :=
  positiveD_add_negativeD m

/-- Two strands of colour one: the variables of the first slot on the two sides differ on `M_0`
and agree on `M_1`. -/
theorem one_one_first_slot [Nontrivial k] :
    ((positiveCrossing k 1 1).xl (.inl 0) (gen k 1 1 0) : CrossingModule k 1 1) ≠
        (positiveCrossing k 1 1).xr (.inl 0) (gen k 1 1 0) ∧
      ((positiveCrossing k 1 1).xl (.inl 0) (gen k 1 1 1) : CrossingModule k 1 1) =
        (positiveCrossing k 1 1).xr (.inl 0) (gen k 1 1 1) := by
  constructor
  · intro h
    obtain ⟨φ, hl, hr, -, h₁⟩ := exists_evaluation (1 : k) 0
    have h' := (hl (.inl 0) (gen k 1 1 0)).symm.trans
      ((congrArg φ h).trans (hr (.inl 0) (gen k 1 1 0)))
    rw [show φ (gen k 1 1 0) = 1 from h₁] at h'
    simp at h'
  · exact alike_inclOne

/-- A map of a complex of bimodules to itself that commutes with the variables of both sides, keeps
the internal degree and raises the homological degree by `q`. -/
def IsMapOfDegree {k : Type} [CommRing k] {ι κ : Type} {wl : ι → ℤ} {wr : κ → ℤ}
    (M : GradedBimoduleComplex k wl wr) (q : ℤ) (f : M.carrier →ₗ[k] M.carrier) : Prop :=
  (∀ x m, f (M.xl x m) = M.xl x (f m)) ∧ (∀ y m, f (M.xr y m) = M.xr y (f m)) ∧
    ∀ p h m, m ∈ M.piece p h → f m ∈ M.piece p (h + q)

theorem isMapOfDegree_iff {k : Type} [CommRing k] {ι κ : Type} {wl : ι → ℤ} {wr : κ → ℤ}
    {M : GradedBimoduleComplex k wl wr} {q : ℤ} {f : M.carrier →ₗ[k] M.carrier} :
    IsMapOfDegree M q f ↔ M.IsBimodHom M 0 q f :=
  ⟨fun h => ⟨h.1, h.2.1, fun p r m hm => (add_zero p).symm ▸ h.2.2 p r m hm⟩,
    fun h => ⟨h.xl, h.xr, fun p r m hm => add_zero p ▸ h.mem p r m hm⟩⟩

variable {k a b} in
/-- For all colours, the maps of the degree of the differential of a positive crossing are the
differential, up to a scalar for every term, and there is none in the other direction. -/
theorem positive_maps_of_all_colours {f : Module.End k (positiveCrossing k a b).carrier} :
    (IsMapOfDegree (positiveCrossing k a b) 1 f → ∃ u : Fin (min a b + 1) → k,
        ∀ m i, f m i = u i • (positiveCrossing k a b).d m i) ∧
      (IsMapOfDegree (positiveCrossing k a b) (-1) f → f = 0) := by
  rw [isMapOfDegree_iff, isMapOfDegree_iff]
  refine ⟨fun h => ?_, Checks.CrossingUniqueness.eq_zero_of_isBimodHom_positive⟩
  obtain ⟨u, rfl⟩ := Checks.CrossingUniqueness.exists_eq_scaleTerms_comp_positive h
  exact ⟨u, fun m i => rfl⟩

variable {k a b} in
/-- The same for a negative crossing. -/
theorem negative_maps_of_all_colours {f : Module.End k (negativeCrossing k a b).carrier} :
    (IsMapOfDegree (negativeCrossing k a b) 1 f → ∃ u : Fin (min a b + 1) → k,
        ∀ m i, f m i = u i • (negativeCrossing k a b).d m i) ∧
      (IsMapOfDegree (negativeCrossing k a b) (-1) f → f = 0) := by
  rw [isMapOfDegree_iff, isMapOfDegree_iff]
  refine ⟨fun h => ?_, Checks.CrossingUniqueness.eq_zero_of_isBimodHom_negative⟩
  obtain ⟨u, rfl⟩ := Checks.CrossingUniqueness.exists_eq_scaleTerms_comp_negative h
  exact ⟨u, fun m i => rfl⟩

/-- Two strands of colour one cross positively: up to scalars the differential is the only map of
its degree, and there is none in the other direction. -/
theorem positive_maps (f : Module.End k (positiveCrossing k 1 1).carrier) :
    (IsMapOfDegree (positiveCrossing k 1 1) 1 f ↔ ∃ c : k, f = c • (positiveCrossing k 1 1).d) ∧
      (IsMapOfDegree (positiveCrossing k 1 1) (-1) f ↔ f = 0) := by
  rw [isMapOfDegree_iff, isMapOfDegree_iff]
  refine ⟨⟨exists_smul_positive, ?_⟩, ⟨eq_zero_positive, ?_⟩⟩
  · rintro ⟨c, rfl⟩
    exact (isBimodHom_d _).smul c
  · rintro rfl
    exact .zero _ _ _ _

/-- Two strands of colour one cross negatively: up to scalars the differential is the only map of
its degree, and there is none in the other direction. -/
theorem negative_maps (f : Module.End k (negativeCrossing k 1 1).carrier) :
    (IsMapOfDegree (negativeCrossing k 1 1) 1 f ↔ ∃ c : k, f = c • (negativeCrossing k 1 1).d) ∧
      (IsMapOfDegree (negativeCrossing k 1 1) (-1) f ↔ f = 0) := by
  rw [isMapOfDegree_iff, isMapOfDegree_iff]
  refine ⟨⟨exists_smul_negative, ?_⟩, ⟨eq_zero_negative, ?_⟩⟩
  · rintro ⟨c, rfl⟩
    exact (isBimodHom_d _).smul c
  · rintro rfl
    exact .zero _ _ _ _

end

end Soergel.CrossingSanity
