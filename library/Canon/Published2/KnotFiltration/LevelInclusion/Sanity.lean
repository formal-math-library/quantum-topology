/-
Tests for the homology of the levels of the knot filtration.
-/
import Canon.Lemmas.Filtration.NonzeroLevel
import Canon.Lemmas.GridConcordance.Algebra.PointComplex
import Canon.Models.GridConcordance.TrefoilComplex
import Canon.Published2.KnotFiltration.LevelInclusion

/-!
# Tests for the homology of the levels of the knot filtration

The inclusion of a level is non-zero on homology exactly when a cycle of the level is no boundary.
The least such level is `1` for the right-handed trefoil and `0` for the figure eight knot.
-/

noncomputable section

namespace Published2.KnotFiltration.LevelInclusionSanity

open GridConcordance

variable {C : FilteredComplex} {m e : ℤ}

/-- The part of a chain in Maslov degree `e`. -/
private def part (C : FilteredComplex) (e : ℤ) :
    (C.Generator →₀ ZMod 2) →ₗ[ZMod 2] (C.Generator →₀ ZMod 2) where
  toFun x := x.filter fun g => C.maslov g = e
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

private theorem part_apply (x : C.Generator →₀ ZMod 2) (g : C.Generator) :
    part C e x g = if C.maslov g = e then x g else 0 := Finsupp.filter_apply _ _ _

private theorem part_mem (x : C.Generator →₀ ZMod 2) : part C e x ∈ C.grading e := by
  refine (Finsupp.mem_supported' _ _).2 fun g hg => ?_
  rw [part_apply]
  exact if_neg hg

private theorem part_eq_self {x : C.Generator →₀ ZMod 2} (hx : x ∈ C.grading e) :
    part C e x = x := by
  ext g
  rw [part_apply]
  split_ifs with h
  · rfl
  · exact ((Finsupp.mem_supported' _ _).1 hx g h).symm

/-- The boundary of a part of a chain is a part of the boundary. -/
private theorem d_part (C : FilteredComplex) (e : ℤ) :
    C.d ∘ₗ part C (e + 1) = part C e ∘ₗ C.d := by
  refine Finsupp.lhom_ext' fun g => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, part_apply]
  have hs : C.d (Finsupp.single g 1) y ≠ 0 → C.maslov y = C.maslov g - 1 := fun h =>
    C.maslov_of_mem_support g y (Finsupp.mem_support_iff.2 h)
  have hp : part C (e + 1) (Finsupp.single g 1) =
      if C.maslov g = e + 1 then Finsupp.single g 1 else 0 := by
    ext z
    rw [part_apply]
    by_cases hz : g = z
    · subst hz
      split_ifs <;> simp
    · split_ifs <;> simp [hz]
  rw [hp]
  by_cases h : C.d (Finsupp.single g 1) y = 0
  · split_ifs <;> simp [h]
  · have := hs h
    by_cases hg : C.maslov g = e + 1
    · rw [if_pos hg, if_pos (by omega)]
    · rw [if_neg hg, if_neg (by omega)]
      simp

/-- A homogeneous boundary is the boundary of a homogeneous chain. -/
private theorem mem_map_iff {x : C.Generator →₀ ZMod 2} (hx : x ∈ C.grading e) :
    x ∈ (C.grading (e + 1)).map C.d ↔ x ∈ LinearMap.range C.d := by
  refine ⟨fun ⟨y, _, h⟩ => ⟨y, h⟩, fun ⟨y, h⟩ => ⟨part C (e + 1) y, part_mem y, ?_⟩⟩
  rw [← part_eq_self hx, ← h]
  exact LinearMap.congr_fun (d_part C e) y

/-! ### When the inclusion is non-zero -/

/-- A map between subquotients of a module that is induced by an inclusion is zero exactly when the
elements of the smaller submodule lie in the submodule that is divided out. -/
private theorem mapQ_inclusion_eq_zero_iff {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]
    {Z Z' B B' : Submodule k V} (hZ : Z' ≤ Z)
    (hB : B'.comap Z'.subtype ≤ (B.comap Z.subtype).comap (Submodule.inclusion hZ)) :
    Submodule.mapQ _ _ (Submodule.inclusion hZ) hB = 0 ↔ ∀ x ∈ Z', x ∈ B := by
  constructor
  · intro h x hx
    exact (Submodule.Quotient.mk_eq_zero (B.comap Z.subtype)).1
      (LinearMap.congr_fun h (Submodule.Quotient.mk ⟨x, hx⟩))
  · intro h
    refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
    exact (Submodule.Quotient.mk_eq_zero _).2 (h x x.2)

/-- **The inclusion of a level is non-zero on homology exactly when a cycle of the level is no
boundary.** -/
theorem levelInclusion_ne_zero_iff : levelInclusion C m e ≠ 0 ↔
    ∃ x ∈ C.grading e ⊓ C.filtration m, C.d x = 0 ∧ x ∉ LinearMap.range C.d := by
  have h : levelInclusion C m e = 0 ↔
      ∀ x ∈ (C.grading e ⊓ LinearMap.ker C.d) ⊓ C.filtration m, x ∈ (C.grading (e + 1)).map C.d :=
    mapQ_inclusion_eq_zero_iff _ _
  rw [ne_eq, h]
  push Not
  constructor
  · rintro ⟨x, ⟨⟨hx, hd⟩, hm⟩, hr⟩
    exact ⟨x, ⟨hx, hm⟩, hd, fun h => hr ((mem_map_iff hx).2 h)⟩
  · rintro ⟨x, ⟨hx, hm⟩, hd, hr⟩
    exact ⟨x, ⟨⟨hx, hd⟩, hm⟩, fun h => hr ((mem_map_iff hx).1 h)⟩

/-- **Some degree is reached exactly when the level has a non-zero image in the homology of the
complex without its grading**, the image in which the library reads off `τ`. -/
theorem exists_levelInclusion_ne_zero_iff : (∃ e, levelInclusion C m e ≠ 0) ↔
    _root_.FilteredComplex.inducedFiltration C.d C.filtration m ≠ ⊥ := by
  rw [_root_.FilteredComplex.inducedFiltration_ne_bot_iff]
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨x, hx, hd, hr⟩ := levelInclusion_ne_zero_iff.1 he
    exact ⟨x, hx.2, hd, hr⟩
  · rintro ⟨x, hx, hd, hr⟩
    by_contra hn
    push Not at hn
    refine hr ?_
    have := Fintype.ofFinite C.Generator
    have hsum : x = ∑ e ∈ Finset.univ.image C.maslov, part C e x := by
      ext g
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (C.maslov g)]
      · rw [part_apply, if_pos rfl]
      · intro e _ he
        rw [part_apply, if_neg he.symm]
      · simp
    rw [hsum]
    refine sum_mem fun e _ => ?_
    by_contra h
    refine levelInclusion_ne_zero_iff.2 ⟨part C e x, ⟨part_mem x, ?_⟩, ?_, h⟩ (hn e)
    · refine (Finsupp.mem_supported' _ _).2 fun g hg => ?_
      rw [part_apply, (Finsupp.mem_supported' _ _).1 hx g hg, ite_self]
    · have h1 := LinearMap.congr_fun (d_part C (e - 1)) x
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hd, map_zero, sub_add_cancel] at h1
      exact h1

/-- A larger level has a larger image. -/
theorem levelInclusion_ne_zero_of_le {m' : ℤ} (hm : m ≤ m') (h : levelInclusion C m e ≠ 0) :
    levelInclusion C m' e ≠ 0 := by
  obtain ⟨x, hx, hd, hr⟩ := levelInclusion_ne_zero_iff.1 h
  exact levelInclusion_ne_zero_iff.2
    ⟨x, ⟨hx.1, Finsupp.supported_mono (fun _ hg => le_trans hg hm) hx.2⟩, hd, hr⟩

/-- The subquotients of equal submodules are isomorphic by the inclusion. -/
private theorem bijective_mapQ_inclusion {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]
    {Z Z' B B' : Submodule k V} (hZ : Z' ≤ Z)
    (hB : B'.comap Z'.subtype ≤ (B.comap Z.subtype).comap (Submodule.inclusion hZ))
    (h1 : Z ≤ Z') (h2 : B ≤ B') :
    Function.Bijective (Submodule.mapQ _ _ (Submodule.inclusion hZ) hB) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    exact (Submodule.Quotient.mk_eq_zero (B'.comap Z'.subtype)).2
      (h2 ((Submodule.Quotient.mk_eq_zero (B.comap Z.subtype)).1 ha))
  · intro a
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    exact ⟨Submodule.Quotient.mk ⟨x, h1 x.2⟩, rfl⟩

/-- **A level that contains all generators has the homology of the complex.** -/
theorem bijective_levelInclusion (h : ∀ g, C.level g ≤ m) :
    Function.Bijective (levelInclusion C m e) := by
  have ht : C.filtration m = ⊤ := by
    rw [FilteredComplex.filtration,
      show {g | C.level g ≤ m} = Set.univ from Set.eq_univ_of_forall h, Finsupp.supported_univ]
  exact bijective_mapQ_inclusion _ _ (le_inf le_rfl (ht ▸ le_top))
    (Submodule.map_mono (le_inf le_rfl (ht ▸ le_top)))

/-- Below the levels of all generators the homology vanishes. -/
theorem subsingleton_levelHomology (h : ∀ g, m < C.level g) :
    Subsingleton (levelHomology C m e) :=
  Submodule.subsingleton_subquotient fun x hx => by
    have h0 : x = 0 := Finsupp.ext fun g =>
      (Finsupp.mem_supported' _ _).1 hx.2 g fun hg => (h g).not_ge hg
    rw [h0]
    exact zero_mem _

/-- **The inclusion need not be injective**: in the complex of the figure eight knot a cycle of the
level `0` is the boundary of a chain of the level `1`, and of none of the level `0`. -/
theorem exists_not_injective_levelInclusion :
    ∃ (C : FilteredComplex) (m e : ℤ), ¬ Function.Injective (levelInclusion C m e) := by
  refine ⟨figureEightComplex, 0, 0, fun h => ?_⟩
  have h2 : (Finsupp.single 2 1 : Fin 5 →₀ ZMod 2) ∈
      (figureEightComplex.grading 0 ⊓ LinearMap.ker figureEightComplex.d) ⊓
        figureEightComplex.filtration 0 :=
    ⟨⟨Finsupp.single_mem_supported _ _ rfl, figureEightD_single 2⟩,
      Finsupp.single_mem_supported _ _ (le_refl (0 : ℤ))⟩
  have h0 := (injective_iff_map_eq_zero _).1 h (Submodule.Quotient.mk ⟨_, h2⟩)
    ((Submodule.Quotient.mk_eq_zero _).2
      ⟨Finsupp.single 1 1, Finsupp.single_mem_supported _ _ rfl, figureEightD_single 1⟩)
  obtain ⟨y, ⟨hy, hy'⟩, hd⟩ := (Submodule.Quotient.mk_eq_zero _).1 h0
  have hy0 : y = 0 := by
    ext g
    by_contra hg
    have h1 := (Finsupp.mem_supported' _ _).1 hy g
    have h2 := (Finsupp.mem_supported' _ _).1 hy' g
    fin_cases g
    · exact hg (h1 fun h' => absurd h' (by decide))
    · exact hg (h2 fun h' => absurd h' (by decide))
    · exact hg (h1 fun h' => absurd h' (by decide))
    · exact hg (h1 fun h' => absurd h' (by decide))
    · exact hg (h1 fun h' => absurd h' (by decide))
  rw [hy0, map_zero] at hd
  exact one_ne_zero (α := ZMod 2)
    (by simpa using (DFunLike.congr_fun hd (2 : Fin 5)).symm)

/-! ### The invariant `τ` of some knots -/

/-- **One generator**, of Maslov grading `M` and level `A`, without differential: the inclusion of
the level `m` is non-zero exactly in degree `M` and for `m ≥ A`.  The unknot has the complex with
`M = A = 0`, so that its `τ` is `0`. -/
theorem levelInclusion_point {M A : ℤ} :
    levelInclusion (FilteredComplex.point M A) m e ≠ 0 ↔ e = M ∧ A ≤ m := by
  rw [levelInclusion_ne_zero_iff]
  constructor
  · rintro ⟨x, ⟨hx, hm⟩, -, hr⟩
    have h0 : x ≠ 0 := fun h => hr (h ▸ zero_mem _)
    exact ⟨by_contra fun h => h0 (FilteredComplex.eq_zero_of_mem_point_grading hx (Ne.symm h)),
      by_contra fun h => h0 (FilteredComplex.eq_zero_of_mem_point_filtration hm (not_le.1 h))⟩
  · rintro ⟨rfl, h⟩
    refine ⟨Finsupp.single () 1, ⟨Finsupp.single_mem_supported _ _ rfl,
      Finsupp.single_mem_supported _ _ h⟩, rfl, ?_⟩
    rintro ⟨y, hy⟩
    exact one_ne_zero (α := ZMod 2) (by simpa using (DFunLike.congr_fun hy ()).symm)

/-- **The right-handed trefoil has `τ = 1`**: in degree `0` the inclusion of the level `m` is
non-zero exactly for `m ≥ 1`. -/
theorem levelInclusion_trefoil : levelInclusion trefoilComplex m 0 ≠ 0 ↔ 1 ≤ m := by
  rw [levelInclusion_ne_zero_iff]
  constructor
  · rintro ⟨x, ⟨hx, hm⟩, -, hr⟩
    by_contra h
    refine hr ⟨0, ?_⟩
    rw [map_zero, eq_comm]
    ext g
    by_contra hg
    have h1 := (Finsupp.mem_supported' _ _).1 hx g
    have h2 := (Finsupp.mem_supported' _ _).1 hm g
    fin_cases g
    · exact hg (h2 fun h' => h h')
    · exact hg (h1 fun h' => absurd h' (by decide))
    · exact hg (h1 fun h' => absurd h' (by decide))
  · intro h
    refine ⟨Finsupp.single 0 1, ⟨Finsupp.single_mem_supported _ _ rfl,
      Finsupp.single_mem_supported _ _ h⟩, trefoilD_single 0, ?_⟩
    rintro ⟨y, hy⟩
    have := DFunLike.congr_fun ((trefoilD_apply y).symm.trans hy) 0
    simp at this

/-- **The figure eight knot has `τ = 0`.** -/
theorem levelInclusion_figureEight : levelInclusion figureEightComplex m 0 ≠ 0 ↔ 0 ≤ m := by
  rw [levelInclusion_ne_zero_iff]
  constructor
  · rintro ⟨x, ⟨hx, hm⟩, -, hr⟩
    by_contra h
    refine hr ⟨0, ?_⟩
    rw [map_zero, eq_comm]
    ext g
    by_contra hg
    have h1 := (Finsupp.mem_supported' _ _).1 hx g
    have h2 := (Finsupp.mem_supported' _ _).1 hm g
    fin_cases g
    · exact hg (h2 fun h' => h h')
    · exact hg (h1 fun h' => absurd h' (by decide))
    · exact hg (h2 fun h' => h h')
    · exact hg (h2 fun h' => h h')
    · exact hg (h1 fun h' => absurd h' (by decide))
  · intro h
    refine ⟨Finsupp.single 0 1, ⟨Finsupp.single_mem_supported _ _ rfl,
      Finsupp.single_mem_supported _ _ h⟩, figureEightD_single 0, ?_⟩
    rintro ⟨y, hy⟩
    have h0 : Finsupp.lapply 0 ∘ₗ figureEightD = 0 := by
      refine Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_
      fin_cases i <;> simp [figureEightD_single]
    have h1 : figureEightD y 0 = 0 := LinearMap.congr_fun h0 y
    rw [show figureEightD y = _ from hy] at h1
    simp at h1

end Published2.KnotFiltration.LevelInclusionSanity

end
