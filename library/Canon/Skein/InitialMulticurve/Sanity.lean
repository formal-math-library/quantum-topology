import Canon.Lemmas.Skein.SegmentCurves
import Canon.Skein.Algebra.WeightFiltration.Sanity
import Canon.Skein.InitialMulticurve
import Canon.Skein.MulticurveLink.Sanity
import Canon.Skein.SimpleMulticurveClass.Sanity

/-!
# Tests for the initial multicurve

* The order: curve classes determine the class of a multicurve, the graded lexicographic order is
  a strict total order, more curves is greater, for equal numbers the greatest curve in which
  two multicurves differ decides, and single curves compare as their classes.  On the compact square
  with the midpoints of its sides marked the two middle segments are not homotopic, and compare.
* The leading term is unique and exists exactly for non-zero coefficients.  When the simple
  multicurves form a basis, `in(x)` is the leading term of the coordinates of `x`, and `none` only
  at `0`.
* Values: a simple multicurve is its own initial multicurve; multiplying by a power of `q ^ (1/2)`
  changes nothing; the greater power decides before the order; at a crossing with simple
  resolutions the `A`-resolution is initial, and at a merge of ends the simultaneous link is.
* In the plane with three marked points, the empty multicurve and two segments give combinations
  in which each of the rules decides.
* In the plane in which every point off one open segment is marked, the empty multicurve and the
  segment are proved to be a basis, and `in` is computed.
* On the empty surface the multicurves form a basis and `in` of the empty skein is empty.
-/

namespace Skein.InitialMulticurveSanity

open HomotopicMulticurves Set LaurentPolynomial
open scoped Manifold ContDiff

noncomputable section

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

/-- The integral powers of the unit `q ^ (1 / 2)` are the powers of `T`. -/
theorem coe_unit_zpow (n : ℤ) :
    ((((isUnit_T (R := ℤ) 1).unit) ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add_one, Units.val_mul, ih, IsUnit.unit_spec, ← T_add]
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih, Units.inv_eq_of_mul_eq_one_right
      (show ((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) * T (-1) = 1 by
        rw [IsUnit.unit_spec, ← T_add]; simp), ← T_add, ← sub_eq_add_neg]

section Order

/-- The multiset of curve classes determines the class of a simple multicurve. -/
theorem curveClasses_injective :
    Function.Injective (SimpleMulticurveClass.curveClasses (I := I) (S := S) (M := M)) := by
  intro x y h
  obtain ⟨⟨X, hX⟩, rfl⟩ := Quot.exists_rep x
  obtain ⟨⟨Y, hY⟩, rfl⟩ := Quot.exists_rep y
  refine Quot.sound ((HomotopicMulticurvesSanity.homotopicMulticurves_iff_rel X Y).2 ?_)
  exact (Multiset.rel_map.1 (Multiset.rel_eq.2 h)).mono fun a _ b _ hab =>
    HomotopicMulticurvesSanity.homotopic_equivalence.eqvGen_iff.1 (Quot.eqvGen_exact hab)

/-- The curve classes of the class of a multicurve. -/
theorem curveClasses_mk (X : Multiset (MarkedCurve I S M)) (hX : IsSimpleMulticurve X) :
    (SimpleMulticurveClass.mk X hX).curveClasses = X.map (Quot.mk _) :=
  rfl

variable [LinearOrder (Quot (MarkedCurve.Homotopic (I := I) (S := S) (M := M)))]

/-- The order of simple multicurves is a strict total order. -/
theorem gradedLexLT_strictTotal :
    (∀ X : SimpleMulticurveClass I M, ¬ X.GradedLexLT X) ∧
      (∀ X Y Z : SimpleMulticurveClass I M,
        X.GradedLexLT Y → Y.GradedLexLT Z → X.GradedLexLT Z) ∧
      ∀ X Y : SimpleMulticurveClass I M, X.GradedLexLT Y ∨ X = Y ∨ Y.GradedLexLT X :=
  ⟨fun _ => WeightFiltrationSanity.isGradedLexLT_strictTotal.1 _,
    fun _ _ _ => WeightFiltrationSanity.isGradedLexLT_strictTotal.2.1 _ _ _,
    fun X Y => (WeightFiltrationSanity.isGradedLexLT_strictTotal.2.2 X.curveClasses
      Y.curveClasses).imp_right fun h => h.imp_left fun e => curveClasses_injective e⟩

/-- A multicurve with more curves is greater. -/
theorem gradedLexLT_of_card_lt {X Y : Multiset (MarkedCurve I S M)} (hX : IsSimpleMulticurve X)
    (hY : IsSimpleMulticurve Y) (h : Multiset.card X < Multiset.card Y) :
    (SimpleMulticurveClass.mk X hX).GradedLexLT (SimpleMulticurveClass.mk Y hY) :=
  Or.inl (by rw [curveClasses_mk, curveClasses_mk, Multiset.card_map, Multiset.card_map]; exact h)

/-- For equal numbers of curves the greatest curve in the two differences decides. -/
theorem gradedLexLT_iff_greatest (X Y : SimpleMulticurveClass I M) :
    X.GradedLexLT Y ↔ Multiset.card X.curveClasses < Multiset.card Y.curveClasses ∨
      (Multiset.card X.curveClasses = Multiset.card Y.curveClasses ∧ X ≠ Y ∧
        ∃ a ∈ Y.curveClasses - X.curveClasses,
          ∀ b ∈ (X.curveClasses - Y.curveClasses) + (Y.curveClasses - X.curveClasses), b ≤ a) :=
  (WeightFiltrationSanity.isGradedLexLT_iff_greatest _ _).trans
    (or_congr Iff.rfl (and_congr Iff.rfl (and_congr curveClasses_injective.ne_iff Iff.rfl)))

/-- **Single curves** compare as their classes in the given order. -/
theorem gradedLexLT_singleton_iff {c d : MarkedCurve I S M} (hc : IsSimpleMulticurve {c})
    (hd : IsSimpleMulticurve {d}) :
    (SimpleMulticurveClass.mk {c} hc).GradedLexLT (SimpleMulticurveClass.mk {d} hd) ↔
      (Quot.mk MarkedCurve.Homotopic c : Quot (MarkedCurve.Homotopic (M := M))) <
        Quot.mk MarkedCurve.Homotopic d := by
  have key : ∀ {c d : MarkedCurve I S M} (hc : IsSimpleMulticurve {c})
      (hd : IsSimpleMulticurve {d}),
      (Quot.mk MarkedCurve.Homotopic c : Quot (MarkedCurve.Homotopic (M := M))) <
        Quot.mk MarkedCurve.Homotopic d →
      (SimpleMulticurveClass.mk {c} hc).GradedLexLT (SimpleMulticurveClass.mk {d} hd) :=
    fun {c d} hc hd h => Or.inr ⟨by simp [curveClasses_mk], 0, {Quot.mk _ c}, {Quot.mk _ d},
      by simp, by simp [curveClasses_mk], by simp [curveClasses_mk],
      fun y hy => ⟨Quot.mk _ d, Multiset.mem_singleton_self _, by
        rw [Multiset.mem_singleton.1 hy]; exact h⟩⟩
  refine ⟨fun h => ?_, key hc hd⟩
  by_contra hlt
  rcases (not_lt.1 hlt).lt_or_eq with h' | h'
  · exact gradedLexLT_strictTotal.1 _ (gradedLexLT_strictTotal.2.1 _ _ _ h (key hd hc h'))
  · have e : SimpleMulticurveClass.mk {c} hc = SimpleMulticurveClass.mk {d} hd :=
      curveClasses_injective (by simp [curveClasses_mk, h'])
    exact gradedLexLT_strictTotal.1 _ (e ▸ h)

/-- There is at most one leading term. -/
theorem isInitialTerm_unique {c : SimpleMulticurveClass I M →₀ ℤ[T;T⁻¹]}
    {X Y : SimpleMulticurveClass I M} (hX : IsInitialTerm c X) (hY : IsInitialTerm c Y) :
    X = Y := by
  obtain ⟨k, hk, hk', hX'⟩ := hX
  obtain ⟨l, hl, hl', hY'⟩ := hY
  obtain rfl : k = l := le_antisymm (hl' X k hk) (hk' Y l hl)
  by_contra hne
  exact gradedLexLT_strictTotal.1 _
    (gradedLexLT_strictTotal.2.1 _ _ _ (hY' X hne hk) (hX' Y (Ne.symm hne) hl))

/-- A non-zero family of coefficients has a leading term. -/
theorem exists_isInitialTerm {c : SimpleMulticurveClass I M →₀ ℤ[T;T⁻¹]} (hc : c ≠ 0) :
    ∃ X, IsInitialTerm c X := by
  classical
  let s : Finset ℤ := c.support.biUnion fun X => (c X).coeff.support
  have mem_s : ∀ k, k ∈ s ↔ ∃ X, (c X).coeff k ≠ 0 := fun k => by
    simp only [s, Finset.mem_biUnion, Finsupp.mem_support_iff]
    exact ⟨fun ⟨X, _, h⟩ => ⟨X, h⟩, fun ⟨X, h⟩ => ⟨X, fun h0 => h (by rw [h0]; rfl), h⟩⟩
  have hs : s.Nonempty := by
    obtain ⟨X, hX⟩ := Finsupp.ne_iff.1 hc
    by_contra he
    refine hX (LaurentPolynomial.ext fun k => ?_)
    by_contra hk
    exact he ⟨k, (mem_s k).2 ⟨X, hk⟩⟩
  let t : Finset (SimpleMulticurveClass I M) :=
    c.support.filter fun X => (c X).coeff (s.max' hs) ≠ 0
  have mem_t : ∀ X, X ∈ t ↔ (c X).coeff (s.max' hs) ≠ 0 := fun X => by
    simp only [t, Finset.mem_filter, Finsupp.mem_support_iff]
    exact ⟨And.right, fun h => ⟨fun h0 => h (by rw [h0]; rfl), h⟩⟩
  have greatest : ∀ u : Finset (SimpleMulticurveClass I M), u.Nonempty →
      ∃ X ∈ u, ∀ Y ∈ u, Y ≠ X → Y.GradedLexLT X := fun u hu => by
    induction hu using Finset.Nonempty.cons_induction with
    | singleton a => exact ⟨a, Finset.mem_singleton_self a,
        fun Y hY hne => absurd (Finset.mem_singleton.1 hY) hne⟩
    | cons a u ha hu ih =>
      obtain ⟨X, hXu, hX⟩ := ih
      rcases gradedLexLT_strictTotal.2.2 a X with h | h | h
      · refine ⟨X, Finset.mem_cons_of_mem hXu, fun Y hY hne => ?_⟩
        rcases Finset.mem_cons.1 hY with rfl | hY
        · exact h
        · exact hX Y hY hne
      · exact absurd (h ▸ hXu) ha
      · refine ⟨a, Finset.mem_cons_self a u, fun Y hY hne => ?_⟩
        rcases Finset.mem_cons.1 hY with rfl | hY
        · exact absurd rfl hne
        · by_cases hYX : Y = X
          · exact hYX ▸ h
          · exact gradedLexLT_strictTotal.2.1 _ _ _ (hX Y hY hYX) h
  obtain ⟨X₀, hX₀⟩ := (mem_s _).1 (s.max'_mem hs)
  obtain ⟨X, hX, hX'⟩ := greatest t ⟨X₀, (mem_t X₀).2 hX₀⟩
  exact ⟨X, s.max' hs, (mem_t X).1 hX,
    fun Y l hl => s.le_max' l ((mem_s l).2 ⟨Y, hl⟩),
    fun Y hne hY => hX' Y ((mem_t Y).2 hY) hne⟩

/-- The zero family has no leading term. -/
theorem not_isInitialTerm_zero (X : SimpleMulticurveClass I M) :
    ¬ IsInitialTerm (0 : SimpleMulticurveClass I M →₀ ℤ[T;T⁻¹]) X := fun ⟨_, h, _⟩ => h rfl

omit [LinearOrder (Quot (MarkedCurve.Homotopic (I := I) (S := S) (M := M)))] in
/-- The coefficient of `T ^ l` in `T ^ m` at one place. -/
theorem coeff_single_T (X Y : SimpleMulticurveClass I M) (m l : ℤ) [Decidable (Y = X)] :
    ((Finsupp.single X (T m : ℤ[T;T⁻¹])) Y).coeff l = if Y = X ∧ l = m then 1 else 0 := by
  classical
  by_cases h : Y = X
  · subst h
    rw [Finsupp.single_eq_same, T_apply]
    simp [eq_comm]
  · rw [Finsupp.single_eq_of_ne h, if_neg fun h' => h h'.1]
    rfl

/-- The only term of `T ^ m` at `X` is `X`. -/
theorem isInitialTerm_single (X : SimpleMulticurveClass I M) (m : ℤ) :
    IsInitialTerm (Finsupp.single X (T m : ℤ[T;T⁻¹])) X := by
  classical
  refine ⟨m, by rw [coeff_single_T]; simp, fun Y l h => ?_, fun Y hne h => ?_⟩
  · rw [coeff_single_T] at h
    by_contra hl
    exact h (if_neg fun h' => hl h'.2.le)
  · rw [coeff_single_T] at h
    exact absurd (if_neg fun h' => hne h'.1) h

/-- **The power decides first**: of two terms the one with the greater power of `q ^ (1 / 2)` is
initial, however the multicurves compare. -/
theorem isInitialTerm_greater_power (X Y : SimpleMulticurveClass I M) {m n : ℤ} (h : n < m) :
    IsInitialTerm (Finsupp.single X (T m : ℤ[T;T⁻¹]) + Finsupp.single Y (T n)) X := by
  classical
  refine ⟨m, ?_, fun Z l hl => ?_, fun Z hne hZ => ?_⟩
  · simp only [Finsupp.add_apply, AddMonoidAlgebra.coeff_add, coeff_single_T]
    simp [h.ne']
  · simp only [Finsupp.add_apply, AddMonoidAlgebra.coeff_add, coeff_single_T] at hl
    by_contra hlm
    rw [if_neg fun h' => hlm h'.2.le, if_neg fun h' => hlm (h'.2.le.trans h.le)] at hl
    exact hl rfl
  · simp only [Finsupp.add_apply, AddMonoidAlgebra.coeff_add, coeff_single_T] at hZ
    rw [if_neg fun h' => hne h'.1, if_neg fun h' => h.ne' h'.2] at hZ
    exact absurd rfl hZ

/-- **At one power the order decides**: of two terms with the same power the greater multicurve
is initial. -/
theorem isInitialTerm_same_power {X Y : SimpleMulticurveClass I M} (h : Y.GradedLexLT X) (m : ℤ) :
    IsInitialTerm (Finsupp.single X (T m : ℤ[T;T⁻¹]) + Finsupp.single Y (T m)) X := by
  classical
  have hne : X ≠ Y := fun e => gradedLexLT_strictTotal.1 Y (e ▸ h)
  refine ⟨m, ?_, fun Z l hl => ?_, fun Z hZX hZ => ?_⟩
  · simp only [Finsupp.add_apply, AddMonoidAlgebra.coeff_add, coeff_single_T]
    simp [hne]
  · simp only [Finsupp.add_apply, AddMonoidAlgebra.coeff_add, coeff_single_T] at hl
    by_contra hlm
    rw [if_neg fun h' => hlm h'.2.le, if_neg fun h' => hlm h'.2.le] at hl
    exact hl rfl
  · simp only [Finsupp.add_apply, AddMonoidAlgebra.coeff_add, coeff_single_T] at hZ
    rw [if_neg fun h' => hZX h'.1] at hZ
    by_cases hZY : Z = Y
    · exact hZY ▸ h
    · rw [if_neg fun h' => hZY h'.1] at hZ
      exact absurd rfl hZ

variable {o : Manifold.Orientation I S}
  (b : Module.Basis (SimpleMulticurveClass I M) ℤ[T;T⁻¹] (MulticurveLink.SkeinQuotient I M o))
  (hb : ∀ X hX, b (SimpleMulticurveClass.mk X hX) = SimpleMulticurveClass.skein o X hX)

omit [LinearOrder (Quot (MarkedCurve.Homotopic (I := I) (S := S) (M := M)))] in
include hb in
/-- When the simple multicurves form a basis, the coordinates of `x` are its only expansion. -/
theorem isExpansion_iff (x : MulticurveLink.SkeinQuotient I M o)
    (c : SimpleMulticurveClass I M →₀ ℤ[T;T⁻¹]) : IsExpansion o x c ↔ c = b.repr x := by
  have key : ∀ r : SimpleMulticurveClass I M →
      {X : Multiset (MarkedCurve I S M) // IsSimpleMulticurve X},
      (∀ X, SimpleMulticurveClass.mk (r X).1 (r X).2 = X) →
      (c.sum fun X a => a • SimpleMulticurveClass.skein o (r X).1 (r X).2) =
        b.repr.symm c := fun r hr => by
    rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply]
    exact Finsupp.sum_congr fun X _ => by rw [← hb, hr]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rw [key r hr, LinearEquiv.apply_symm_apply]
  · rintro rfl
    choose r hr hr' using SimpleMulticurveClassSanity.exists_mk_eq (I := I) (M := M)
    refine ⟨fun X => ⟨r X, hr X⟩, hr', ?_⟩
    rw [key _ hr', LinearEquiv.symm_apply_apply]

include hb in
/-- **The leading term of the coordinates.** When the simple multicurves form a basis, `in(x)` is
`X` exactly when `X` is the leading term of the coordinates of `x`. -/
theorem initialMulticurve_eq_some_iff (x : MulticurveLink.SkeinQuotient I M o)
    (X : SimpleMulticurveClass I M) :
    initialMulticurve o x = some X ↔ IsInitialTerm (b.repr x) X := by
  classical
  have h1 : ∀ Y, (∃ c, IsExpansion o x c ∧ IsInitialTerm c Y) ↔ IsInitialTerm (b.repr x) Y :=
    fun Y => by simp [isExpansion_iff b hb]
  unfold initialMulticurve
  simp only [h1]
  constructor
  · intro h
    split_ifs at h with hex
    exact Option.some.inj h ▸ hex.choose_spec.1
  · intro h
    have hex : ∃! Y, IsInitialTerm (b.repr x) Y := ⟨X, h, fun Y hY => isInitialTerm_unique hY h⟩
    rw [dif_pos hex]
    exact congrArg some (isInitialTerm_unique hex.choose_spec.1 h)

include b hb in
/-- `in(x)` is `none` only at `0`. -/
theorem initialMulticurve_eq_none_iff (x : MulticurveLink.SkeinQuotient I M o) :
    initialMulticurve o x = none ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    obtain ⟨X, hX⟩ := exists_isInitialTerm (c := b.repr x) fun h0 => hx (by simpa using h0)
    rw [(initialMulticurve_eq_some_iff b hb x X).2 hX] at h
    exact Option.some_ne_none X h
  · rintro rfl
    rw [Option.eq_none_iff_forall_ne_some]
    intro X h
    rw [initialMulticurve_eq_some_iff b hb, map_zero] at h
    exact not_isInitialTerm_zero X h

omit [LinearOrder (Quot (MarkedCurve.Homotopic (I := I) (S := S) (M := M)))] in
/-- The basis with the law is unique, so the coordinates are determined. -/
theorem basis_unique
    (b' : Module.Basis (SimpleMulticurveClass I M) ℤ[T;T⁻¹] (MulticurveLink.SkeinQuotient I M o))
    (hb' : ∀ X hX, b' (SimpleMulticurveClass.mk X hX) = SimpleMulticurveClass.skein o X hX)
    (hb'' : ∀ X hX, b (SimpleMulticurveClass.mk X hX) = SimpleMulticurveClass.skein o X hX) :
    b = b' :=
  Module.Basis.eq_of_apply_eq fun x => by
    obtain ⟨X, hX, rfl⟩ := SimpleMulticurveClassSanity.exists_mk_eq x
    rw [hb' X hX, hb'' X hX]

include b hb in
/-- **A simple multicurve is its own initial multicurve**, also after multiplication by any power
of `q ^ (1 / 2)`. -/
theorem initialMulticurve_skein (m : ℤ) (X : Multiset (MarkedCurve I S M))
    (hX : IsSimpleMulticurve X) :
    initialMulticurve o ((T m : ℤ[T;T⁻¹]) • SimpleMulticurveClass.skein o X hX) =
      some (SimpleMulticurveClass.mk X hX) := by
  rw [initialMulticurve_eq_some_iff b hb, ← hb X hX, map_smul, b.repr_self, Finsupp.smul_single,
    smul_eq_mul, mul_one]
  exact isInitialTerm_single _ m

/-- The class of a link in the skein module. -/
def linkSkein (o : Manifold.Orientation I S) (L : MulticurveLink I M) :
    MulticurveLink.SkeinQuotient I M o :=
  Submodule.Quotient.mk (Finsupp.single (MulticurveLinkClass.mk L) 1)

include b hb in
/-- **A crossing**: if the two resolutions of a crossing are simple, the `A`-resolution, which
carries `q`, is initial, whatever the order. -/
theorem initialMulticurve_kauffman (L : MulticurveLink I M)
    {X Y : Multiset (MarkedCurve I S M)} (hX : IsSimpleMulticurve X) (hY : IsSimpleMulticurve Y)
    (h : MulticurveLink.IsKauffmanTriple o L (.ofSimple X hX) (.ofSimple Y hY)) :
    initialMulticurve o (linkSkein o L) = some (SimpleMulticurveClass.mk X hX) := by
  have hu : ((isUnit_T (R := ℤ) 1).unit : ℤ[T;T⁻¹]) = T 1 := IsUnit.unit_spec _
  have hui : (((isUnit_T (R := ℤ) 1).unit⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T (-1) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hu, ← T_add]; simp)
  have he : linkSkein o L = (T 2 : ℤ[T;T⁻¹]) • b (SimpleMulticurveClass.mk X hX) +
      (T (-2) : ℤ[T;T⁻¹]) • b (SimpleMulticurveClass.mk Y hY) := by
    rw [hb, hb, SimpleMulticurveClass.skein, SimpleMulticurveClass.skein, linkSkein,
      ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
      Submodule.Quotient.eq]
    refine Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨L, _, _, h, ?_⟩)))
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one, Units.val_pow_eq_pow_val, hu, hui,
      T_pow]
    rw [sub_sub]
    norm_num
  rw [initialMulticurve_eq_some_iff b hb, he, map_add, map_smul, map_smul, b.repr_self, b.repr_self,
    Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  exact isInitialTerm_greater_power _ _ (by norm_num)

include b hb in
/-- **Ends at a marked point**: a link that merges to a simple multicurve has it as initial
multicurve. -/
theorem initialMulticurve_merge (L : MulticurveLink I M) {n : ℤ}
    {X : Multiset (MarkedCurve I S M)} (hX : IsSimpleMulticurve X)
    (h : MulticurveLink.IsBoundaryMerge o L (.ofSimple X hX) n) :
    initialMulticurve o (linkSkein o L) = some (SimpleMulticurveClass.mk X hX) := by
  have hu : ((((isUnit_T (R := ℤ) 1).unit) ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = T n := coe_unit_zpow n
  have he : linkSkein o L = (T n : ℤ[T;T⁻¹]) • SimpleMulticurveClass.skein o X hX := by
    rw [SimpleMulticurveClass.skein, linkSkein, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    refine Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨L, _, n, h, ?_⟩)))
    rw [Finsupp.smul_single, smul_eq_mul, mul_one, hu]
  rw [he]
  exact initialMulticurve_skein b hb n X hX

end Order

section Plane

attribute [local instance] Complex.finrank_real_complex_fact

/-- **In the plane** with the marked points `0`, `1`, `2`, let `Z` be the empty multicurve and
`P`, `Q` the two segments, ordered `Q` before `P`.  Then `P` is initial in `P + Z` and in
`P + Q`, `Z` is not initial in `P + Z` and `Q` not in `P + Q`, while `Z` is initial in
`q ^ (1/2) Z + P`. -/
theorem plane_values :
    ∃ (_ : LinearOrder (Quot (MarkedCurve.Homotopic (I := 𝓘(ℝ, ℂ)) (S := ℂ)
        (M := ({0, 1, 2} : Set ℂ)))))
      (Z P Q : SimpleMulticurveClass 𝓘(ℝ, ℂ) ({0, 1, 2} : Set ℂ)),
      Z.curveClasses = 0 ∧ P ≠ Q ∧ Multiset.card P.curveClasses = 1 ∧
        Multiset.card Q.curveClasses = 1 ∧
        IsInitialTerm (Finsupp.single P (T 0) + Finsupp.single Z (T 0)) P ∧
        ¬ IsInitialTerm (Finsupp.single P (T 0) + Finsupp.single Z (T 0)) Z ∧
        IsInitialTerm (Finsupp.single P (T 0) + Finsupp.single Q (T 0)) P ∧
        ¬ IsInitialTerm (Finsupp.single P (T 0) + Finsupp.single Q (T 0)) Q ∧
        IsInitialTerm (Finsupp.single Z (T 1) + Finsupp.single P (T 0)) Z := by
  obtain ⟨c, d, -, -, -, -, hc, hd, hne⟩ := SimpleMulticurveClassSanity.exists_mk_ne_mk
  classical
  let : LinearOrder (Quot (MarkedCurve.Homotopic (I := 𝓘(ℝ, ℂ)) (S := ℂ)
    (M := ({0, 1, 2} : Set ℂ)))) := linearOrderOfSTO WellOrderingRel
  have key : ∀ (c d : MarkedCurve 𝓘(ℝ, ℂ) ℂ {0, 1, 2}) (hc : IsSimpleMulticurve {c})
      (hd : IsSimpleMulticurve {d}),
      (SimpleMulticurveClass.mk {d} hd).GradedLexLT (SimpleMulticurveClass.mk {c} hc) →
      ∃ (Z P Q : SimpleMulticurveClass 𝓘(ℝ, ℂ) ({0, 1, 2} : Set ℂ)),
        Z.curveClasses = 0 ∧ P ≠ Q ∧ Multiset.card P.curveClasses = 1 ∧
          Multiset.card Q.curveClasses = 1 ∧
          IsInitialTerm (Finsupp.single P (T 0) + Finsupp.single Z (T 0)) P ∧
          ¬ IsInitialTerm (Finsupp.single P (T 0) + Finsupp.single Z (T 0)) Z ∧
          IsInitialTerm (Finsupp.single P (T 0) + Finsupp.single Q (T 0)) P ∧
          ¬ IsInitialTerm (Finsupp.single P (T 0) + Finsupp.single Q (T 0)) Q ∧
          IsInitialTerm (Finsupp.single Z (T 1) + Finsupp.single P (T 0)) Z := by
    intro c d hc hd hlt
    have hz : IsSimpleMulticurve (0 : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ {0, 1, 2})) :=
      SimpleMulticurveClassSanity.isSimpleMulticurve_zero
    have hcard := gradedLexLT_of_card_lt hz hc (by simp)
    have hP := isInitialTerm_same_power hcard 0
    have hQ := isInitialTerm_same_power hlt 0
    refine ⟨.mk 0 hz, .mk {c} hc, .mk {d} hd, rfl,
      fun e => gradedLexLT_strictTotal.1 _ (e ▸ hlt), rfl, rfl, hP, fun h => ?_, hQ, fun h => ?_,
      isInitialTerm_greater_power _ _ zero_lt_one⟩
    · exact gradedLexLT_strictTotal.1 _ ((isInitialTerm_unique hP h) ▸ hcard)
    · exact gradedLexLT_strictTotal.1 _ ((isInitialTerm_unique hQ h) ▸ hlt)
  refine ⟨inferInstance, ?_⟩
  rcases gradedLexLT_strictTotal.2.2 (SimpleMulticurveClass.mk {d} hd)
    (SimpleMulticurveClass.mk {c} hc) with h | h | h
  · exact key c d hc hd h
  · exact absurd h.symm hne
  · exact key d c hd hc h

/-- **The number of curves comes first.** For some order of the curves of the plane with the
marked points `0`, `1`, `2`, a multicurve `A` of one curve and a multicurve `B` of two, all lower
than that of `A`: at one power `B` is initial and `A` is not. -/
theorem plane_grading :
    ∃ (_ : LinearOrder (Quot (MarkedCurve.Homotopic (I := 𝓘(ℝ, ℂ)) (S := ℂ)
        (M := ({0, 1, 2} : Set ℂ)))))
      (A B : SimpleMulticurveClass 𝓘(ℝ, ℂ) ({0, 1, 2} : Set ℂ)),
      Multiset.card A.curveClasses = 1 ∧ Multiset.card B.curveClasses = 2 ∧
        (∀ a ∈ A.curveClasses, ∀ b ∈ B.curveClasses, b < a) ∧
        IsInitialTerm (Finsupp.single A (T 0) + Finsupp.single B (T 0)) B ∧
        ¬ IsInitialTerm (Finsupp.single A (T 0) + Finsupp.single B (T 0)) A := by
  classical
  obtain ⟨d, hdl, hd⟩ := SimpleMulticurveClassSanity.exists_graphArc {0, 1, 2} 1 (fun _ => 0)
    contDiff_const rfl rfl (by simp) (by norm_num) (by rintro z (rfl | rfl | rfl) <;> norm_num)
  obtain ⟨c, hcl, hc⟩ := SimpleMulticurveClassSanity.exists_graphArc {0, 1, 2} 0 (fun _ => 0)
    contDiff_const rfl rfl (by simp) (by simp) (by rintro z (rfl | rfl | rfl) <;> simp)
  have hg : ContDiff ℝ ∞ fun t : ℝ => t * (1 - t) := by fun_prop
  obtain ⟨e, hel, he⟩ := SimpleMulticurveClassSanity.exists_graphArc {0, 1, 2} 0
    (fun t => t * (1 - t)) hg (by simp) (by simp) (by simp) (by simp)
    (by rintro z (rfl | rfl | rfl) <;> simp)
  have hce : IsSimpleMulticurve {c, e} :=
    SimpleMulticurveClassSanity.isSimpleMulticurve_pair_of_graphs contDiff_const hg ⟨hcl, hc⟩
      ⟨hel, he⟩ (fun t ht => (mul_pos ht.1 (by linarith [ht.2])).ne)
      (by rw [SimpleMulticurveClassSanity.deriv_mul_one_sub]; norm_num)
      (by rw [SimpleMulticurveClassSanity.deriv_mul_one_sub]; norm_num)
  have hd1 : IsSimpleMulticurve {d} :=
    SimpleMulticurveClassSanity.isSimpleMulticurve_singleton_of_injOn hdl fun t ht u hu htu => by
      rw [hd t ht, hd u hu] at htu
      simpa using congrArg Complex.re htu
  have hne : ∀ (x : MarkedCurve 𝓘(ℝ, ℂ) ℂ {0, 1, 2}) (hx : IsSimpleMulticurve {x}),
      x.toFun 0 = 0 → (Quot.mk MarkedCurve.Homotopic x :
        Quot (MarkedCurve.Homotopic (M := ({0, 1, 2} : Set ℂ)))) ≠ Quot.mk _ d := by
    intro x hx hx0 h
    have h' : SimpleMulticurveClass.mk {x} hx = SimpleMulticurveClass.mk {d} hd1 :=
      curveClasses_injective (by rw [curveClasses_mk, curveClasses_mk]; simp [h])
    have h1 := SimpleMulticurveClassSanity.marked_eq_of_mk_eq hx hd1 h'
    have h0 : (0 : ℂ) ∈ {p | p ∈ ({0, 1, 2} : Set ℂ) ∧
        ∃ y ∈ ({x} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ {0, 1, 2})), p ∈ range y.toFun} :=
      ⟨by simp, x, Multiset.mem_singleton_self x, 0, hx0⟩
    rw [h1] at h0
    obtain ⟨-, y, hy, h2⟩ := h0
    rw [Multiset.mem_singleton.1 hy, PlaneMarkedCurve.range_toFun_of_arc_eq hdl hd] at h2
    obtain ⟨t, ht, h3⟩ := h2
    have := congrArg Complex.re h3
    simp at this
    linarith [ht.1]
  have hsub : ∀ x, x = c ∨ x = e → IsSimpleMulticurve {x} := fun x hx =>
    SimpleMulticurveClassSanity.isSimpleMulticurve_of_le (Multiset.singleton_le.2 (by
      rcases hx with rfl | rfl <;> simp)) hce
  have hc0 := hne c (hsub c (Or.inl rfl)) (by rw [hc 0 (left_mem_Icc.2 zero_le_one)]; simp)
  have he0 := hne e (hsub e (Or.inr rfl)) (by rw [he 0 (left_mem_Icc.2 zero_le_one)]; simp)
  let f : Quot (MarkedCurve.Homotopic (I := 𝓘(ℝ, ℂ)) (S := ℂ) (M := ({0, 1, 2} : Set ℂ))) →
      WithTop (Quot (MarkedCurve.Homotopic (I := 𝓘(ℝ, ℂ)) (S := ℂ) (M := ({0, 1, 2} : Set ℂ)))) :=
    fun x => if x = Quot.mk _ d then ⊤ else x
  have hf : Function.Injective f := fun x y h => by
    simp only [f] at h
    split_ifs at h with hx hy hy
    · exact hx.trans hy.symm
    · exact absurd h WithTop.top_ne_coe
    · exact absurd h WithTop.coe_ne_top
    · exact WithTop.coe_injective h
  let L := @LinearOrder.lift' _ _ (@WithTop.linearOrder _ (linearOrderOfSTO WellOrderingRel)) f hf
  have hlt : ∀ x : Quot (MarkedCurve.Homotopic (I := 𝓘(ℝ, ℂ)) (S := ℂ)
      (M := ({0, 1, 2} : Set ℂ))), x ≠ Quot.mk _ d → x < Quot.mk _ d := fun x hx => by
    have e1 : f x = ↑x := if_neg hx
    have e2 : f (Quot.mk _ d) = ⊤ := if_pos rfl
    show @LT.lt _ (@WithTop.linearOrder _ (linearOrderOfSTO WellOrderingRel)).toLT (f x) _
    rw [e1, e2]
    exact @WithTop.coe_lt_top _ (linearOrderOfSTO WellOrderingRel).toLT x
  have hlt2 := gradedLexLT_of_card_lt hd1 hce (by simp)
  refine ⟨L, .mk {d} hd1, .mk {c, e} hce, rfl, rfl, fun a ha b hb => ?_, ?_, ?_⟩
  · rw [curveClasses_mk, Multiset.map_singleton, Multiset.mem_singleton] at ha
    rw [curveClasses_mk] at hb
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.mem_cons, Multiset.mem_singleton] at hb
    subst ha
    rcases hb with rfl | rfl
    exacts [hlt _ hc0, hlt _ he0]
  · rw [add_comm]
    exact isInitialTerm_same_power hlt2 0
  · intro h
    have hB := isInitialTerm_same_power hlt2 0
    rw [add_comm] at hB
    exact gradedLexLT_strictTotal.1 _ ((isInitialTerm_unique hB h) ▸ hlt2)

end Plane

section Square

open SquareArcModel MulticurveLinkSanity

attribute [local instance] MulticurveLinkSanity.fact_finrank_square

/-- **On a compact surface with marked points on its boundary.** In the square with the midpoints of
its sides marked, each of the two middle segments is a simple multicurve of one curve.  The two are
not homotopic, and they compare as their curves do in the given order. -/
theorem square_gradedLexLT :
    IsCompact (univ : Set Square) ∧ sides.Finite ∧ sides ⊆ sqModel.boundary Square ∧
      ∃ (hh : IsSimpleMulticurve {middleArc true}) (hv : IsSimpleMulticurve {middleArc false}),
        SimpleMulticurveClass.mk {middleArc true} hh ≠ .mk {middleArc false} hv ∧
          ∀ _ : LinearOrder (Quot (MarkedCurve.Homotopic (I := sqModel) (M := sides))),
            (SimpleMulticurveClass.mk {middleArc true} hh).GradedLexLT
                (.mk {middleArc false} hv) ↔
              Quot.mk MarkedCurve.Homotopic (middleArc true) <
                Quot.mk MarkedCurve.Homotopic (middleArc false) := by
  have hs := fun b => SimpleMulticurveClassSanity.isSimpleMulticurve_singleton_of_injOn
    (c := middleArc b) rfl (injOn_middleArc b)
  refine ⟨exists_square_link.2.2.1, exists_square_link.1, exists_square_link.2.1, hs true, hs false,
    fun h => ?_, fun _ => gradedLexLT_singleton_iff _ _⟩
  have he := HomotopicMulticurvesSanity.ends_eq_of_homotopic
    ((HomotopicMulticurvesSanity.homotopicMulticurves_singleton_iff _ _).1
      ((SimpleMulticurveClassSanity.mk_eq_mk_iff (hs true) (hs false)).1 h)) rfl
  have h0 : middle true 0 ∈ ({middle false 0, middle false 1} : Set Square) :=
    he ▸ mem_insert _ _
  have h00 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have h11 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  rcases h0 with h0 | h0 <;> have e := congrArg incl h0 <;>
    simp [incl_middle _ h00, incl_middle _ h11, direction] at e

end Square

section Segment

open SegmentCurves

attribute [local instance] Complex.finrank_real_complex_fact

open Classical in
/-- In the plane in which every point off one open segment is marked, two simple multicurves are
homotopic exactly when they have as many curves, none or one. -/
theorem segment_mk_eq_mk_iff {X Y : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ marked)}
    (hX : IsSimpleMulticurve X) (hY : IsSimpleMulticurve Y) :
    SimpleMulticurveClass.mk X hX = SimpleMulticurveClass.mk Y hY ↔
      Multiset.card X = Multiset.card Y := by
  refine ⟨SimpleMulticurveClassSanity.card_eq_of_mk_eq hX hY, fun h => Quot.sound ?_⟩
  have key : ∀ c : MarkedCurve 𝓘(ℝ, ℂ) ℂ marked, c.Homotopic edge := fun c => by
    obtain ⟨rev, F, hF, hF0, hF1⟩ := exists_homotopy_edge c
    exact ⟨F, hF, hF0, by cases rev; exacts [Or.inl hF1, Or.inr hF1]⟩
  exact ⟨Fintype.equivOfCardEq (by rw [Multiset.card_coe, Multiset.card_coe, h]), fun x =>
    HomotopicMulticurvesSanity.homotopic_trans (key _)
      (HomotopicMulticurvesSanity.homotopic_symm (key _))⟩

/-- **One segment.** In the plane in which every point off one open segment is marked, the simple
multicurves form a basis of the skein module. -/
theorem exists_basis_segment (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) :
    ∃ b : Module.Basis (SimpleMulticurveClass 𝓘(ℝ, ℂ) marked) ℤ[T;T⁻¹]
        (MulticurveLink.SkeinQuotient 𝓘(ℝ, ℂ) marked o),
      ∀ X hX, b (SimpleMulticurveClass.mk X hX) = SimpleMulticurveClass.skein o X hX := by
  choose r hr hr' using SimpleMulticurveClassSanity.exists_mk_eq (I := 𝓘(ℝ, ℂ)) (M := marked)
  obtain ⟨φ, hφ⟩ := exists_linearMap_card o ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit
  have hskein : ∀ (L : MulticurveLink 𝓘(ℝ, ℂ) marked) (X : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ marked))
      (hX : IsSimpleMulticurve X), Multiset.card L.curves = Multiset.card X →
      (Submodule.Quotient.mk (Finsupp.single (MulticurveLinkClass.mk L) 1) :
        MulticurveLink.SkeinQuotient 𝓘(ℝ, ℂ) marked o) = SimpleMulticurveClass.skein o X hX :=
    fun L X hX h => by
      rw [SimpleMulticurveClass.skein, mk_eq_mk (L := L) (L' := .ofSimple X hX) h]
  let v : SimpleMulticurveClass 𝓘(ℝ, ℂ) marked → MulticurveLink.SkeinQuotient 𝓘(ℝ, ℂ) marked o :=
    fun X => SimpleMulticurveClass.skein o (r X) (hr X)
  have hv : ∀ X hX, v (SimpleMulticurveClass.mk X hX) = SimpleMulticurveClass.skein o X hX :=
    fun X hX => hskein (.ofSimple _ (hr _)) X hX
      ((segment_mk_eq_mk_iff (hr _) hX).1 (hr' (SimpleMulticurveClass.mk X hX)))
  have hli : LinearIndependent ℤ[T;T⁻¹] v := by
    refine LinearIndependent.of_comp φ ?_
    have h : ⇑φ ∘ v = (fun n => Finsupp.single n 1) ∘ fun X => Multiset.card (r X) :=
      funext fun X => hφ (.ofSimple (r X) (hr X))
    rw [h]
    refine (Finsupp.linearIndependent_single_one ℤ[T;T⁻¹] ℕ).comp _ fun X Y hXY => ?_
    rw [← hr' X, ← hr' Y]
    exact (segment_mk_eq_mk_iff (hr X) (hr Y)).2 hXY
  have hsp : ⊤ ≤ Submodule.span ℤ[T;T⁻¹] (range v) := by
    rintro x -
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    induction f using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add f g hf hg => exact add_mem hf hg
    | single L a =>
      obtain ⟨L, rfl⟩ : ∃ L', MulticurveLinkClass.mk L' = L := Quot.exists_rep L
      have := subsingleton_of_isTransverse L.transverse
      have h := hskein L L.curves (isSimple_of_subsingleton _) rfl
      rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, Submodule.Quotient.mk_smul]
      exact Submodule.smul_mem _ a (Submodule.subset_span
        ⟨.mk L.curves (isSimple_of_subsingleton _), (hv _ _).trans h.symm⟩)
  exact ⟨Module.Basis.mk hli hsp, fun X hX => (Module.Basis.mk_apply hli hsp _).trans (hv X hX)⟩

open SimpleMulticurveClass in
/-- **Values.** On the same surface, for every order of the curves, let `Z` be the empty multicurve
and `P` the segment.  Then `in(Z) = Z`, `in(P + Z) = P` and `in(P + q ^ (1/2) Z) = Z`, and `in(0)`
is `none`. -/
theorem segment_values (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ)
    [LinearOrder (Quot (MarkedCurve.Homotopic (I := 𝓘(ℝ, ℂ)) (S := ℂ) (M := marked)))] :
    ∃ (Z P : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ marked)) (hZ : IsSimpleMulticurve Z)
      (hP : IsSimpleMulticurve P), Multiset.card Z = 0 ∧ Multiset.card P = 1 ∧
        initialMulticurve o (skein o Z hZ) = some (mk Z hZ) ∧
        initialMulticurve o (skein o P hP + skein o Z hZ) = some (mk P hP) ∧
        initialMulticurve o (skein o P hP + (T 1 : ℤ[T;T⁻¹]) • skein o Z hZ) = some (mk Z hZ) ∧
        initialMulticurve (M := marked) o 0 = none := by
  obtain ⟨b, hb⟩ := exists_basis_segment o
  have hZ : IsSimpleMulticurve (0 : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ marked)) :=
    SimpleMulticurveClassSanity.isSimpleMulticurve_zero
  have hP : IsSimpleMulticurve {edge} :=
    have := subsingleton_of_card (X := {edge}) (by simp)
    isSimple_of_subsingleton _
  have hone : ∀ X hX, skein o X hX = (T 0 : ℤ[T;T⁻¹]) • b (mk X hX) := fun X hX => by
    rw [hb, T_zero, one_smul]
  refine ⟨0, {edge}, hZ, hP, rfl, rfl, ?_, ?_, ?_, (initialMulticurve_eq_none_iff b hb 0).2 rfl⟩
  · have h := initialMulticurve_skein b hb 0 0 hZ
    rwa [T_zero, one_smul] at h
  · rw [initialMulticurve_eq_some_iff b hb, hone, hone, map_add, map_smul, map_smul, b.repr_self,
      b.repr_self, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact isInitialTerm_same_power (gradedLexLT_of_card_lt hZ hP (by simp)) 0
  · rw [initialMulticurve_eq_some_iff b hb, hone, ← hb, map_add, map_smul, map_smul, b.repr_self,
      b.repr_self, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one,
      mul_one, add_comm]
    exact isInitialTerm_greater_power _ _ zero_lt_one

end Segment

section EmptySurface

/-- **On the empty surface** the simple multicurves form a basis of the skein module, and the
initial multicurve of the empty skein is the empty multicurve. -/
theorem exists_basis_of_isEmpty [IsEmpty S] (o : Manifold.Orientation I S)
    [LinearOrder (Quot (MarkedCurve.Homotopic (I := I) (S := S) (M := M)))] :
    ∃ b : Module.Basis (SimpleMulticurveClass I M) ℤ[T;T⁻¹] (MulticurveLink.SkeinQuotient I M o),
      (∀ X hX, b (SimpleMulticurveClass.mk X hX) = SimpleMulticurveClass.skein o X hX) ∧
      ∃ hz : IsSimpleMulticurve (0 : Multiset (MarkedCurve I S M)),
        initialMulticurve o (SimpleMulticurveClass.skein o 0 hz) =
          some (SimpleMulticurveClass.mk 0 hz) := by
  classical
  have hz : IsSimpleMulticurve (0 : Multiset (MarkedCurve I S M)) :=
    SimpleMulticurveClassSanity.isSimpleMulticurve_zero
  have : IsEmpty (MarkedCurve I S M) := ⟨fun c => isEmptyElim (c.toFun 0)⟩
  have hX0 : ∀ X : Multiset (MarkedCurve I S M), X = 0 := fun X =>
    Multiset.eq_zero_of_forall_notMem fun a => isEmptyElim a
  have : Unique (SimpleMulticurveClass I M) :=
    { default := .mk 0 hz
      uniq := fun x => by
        obtain ⟨X, hX, rfl⟩ := SimpleMulticurveClassSanity.exists_mk_eq x
        obtain rfl := hX0 X
        rfl }
  have : Unique (MulticurveLinkClass I M) :=
    { default := .mk (.ofSimple 0 hz)
      uniq := fun x => by
        obtain ⟨⟨C, tr, Ov, h1, h2, h3, h4⟩, rfl⟩ := Quot.exists_rep x
        obtain rfl := hX0 C
        have : Ov = fun a b => ∃ p, a ∈ multicurveStrands (0 : Multiset (MarkedCurve I S M)) p ∧
            b ∈ multicurveStrands (0 : Multiset (MarkedCurve I S M)) p :=
          funext fun a => isEmptyElim a.1
        subst this
        rfl }
  have hrel : MulticurveLink.skeinRelations I M o ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit = ∅ := by
    refine Set.eq_empty_of_forall_notMem ?_
    rintro x (((⟨L, LA, LB, ⟨e, h, -⟩, -⟩ | ⟨L, L₀, n, ⟨p, -, -⟩, -⟩) | ⟨L, L', ⟨c, -⟩, -⟩) |
      ⟨L, ⟨c, -⟩, -⟩)
    · exact isEmptyElim (e.symm 0)
    all_goals first | exact isEmptyElim p | exact isEmptyElim c
  have hbot : Submodule.span ℤ[T;T⁻¹]
      (MulticurveLink.skeinRelations I M o ℤ[T;T⁻¹] (isUnit_T (R := ℤ) 1).unit) = ⊥ := by
    rw [hrel, Submodule.span_empty]
  let e : SimpleMulticurveClass I M ≃ MulticurveLinkClass I M := Equiv.ofUnique _ _
  let b := (Finsupp.basisSingleOne.reindex e.symm).map (Submodule.quotEquivOfEqBot _ hbot).symm
  have hb : ∀ X hX, b (SimpleMulticurveClass.mk X hX) = SimpleMulticurveClass.skein o X hX := by
    intro X hX
    simp only [b, Module.Basis.map_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
      Finsupp.coe_basisSingleOne, Submodule.quotEquivOfEqBot_symm_apply]
    exact congrArg (fun i => Submodule.Quotient.mk (Finsupp.single i 1)) (Subsingleton.elim _ _)
  refine ⟨b, hb, hz, ?_⟩
  have := initialMulticurve_skein b hb 0 0 hz
  rwa [T_zero, one_smul] at this

end EmptySurface

end

end Skein.InitialMulticurveSanity
