import Canon.Topology.Knot.Khovanov.BarNatan.Grading

noncomputable section

open CategoryTheory Limits

universe v u

namespace BarNatanGradingSanity

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Degenerate case: the Hom groups concentrated in degree `0` are a grading of any preadditive
category. Fails if composition is required to raise degrees (`deg (f ≫ g) = deg f + deg g + 1`).
Catalogue: qt-def-graded-category. -/
theorem exists_homGrading_concentrated :
    ∃ G : HomGrading C, ∀ X Y d, G.homDeg X Y d = if d = 0 then ⊤ else ⊥ :=
  ⟨{ homDeg := fun _ _ d => if d = 0 then ⊤ else ⊥
     iSupIndep_homDeg := fun X Y i => by
       rcases eq_or_ne i 0 with rfl | hi
       · exact disjoint_bot_right.mono_right (iSup₂_le fun j hj => by simp [hj])
       · simp [hi]
     iSup_homDeg := fun X Y => le_antisymm le_top (le_iSup_of_le 0 (by simp))
     comp_mem := fun {X Y Z f g a b} hf hg => by
       rcases eq_or_ne a 0 with rfl | ha
       · rcases eq_or_ne b 0 with rfl | hb
         · simp
         · simp only [hb, if_false, AddSubgroup.mem_bot] at hg
           rw [hg, comp_zero]; exact zero_mem _
       · simp only [ha, if_false, AddSubgroup.mem_bot] at hf
         rw [hf, zero_comp]; exact zero_mem _
     id_mem := fun X => by simp }, fun _ _ _ => rfl⟩

/-- The concentrated grading. -/
def concentrated : HomGrading C := (exists_homGrading_concentrated (C := C)).choose

/-- Non-instance: if `𝟙 X ≠ 0`, no grading puts all of `End(X)` in every degree. Fails if the
internal direct sum is weakened to a spanning family of subgroups.
Catalogue: qt-def-graded-category. -/
theorem not_homDeg_eq_top (X : C) (hX : 𝟙 X ≠ 0) (G : HomGrading C) :
    ¬ ∀ d, G.homDeg X X d = ⊤ := fun h =>
  hX ((AddSubgroup.disjoint_def.1 (G.iSupIndep_homDeg X X 0))
    (by rw [h]; exact AddSubgroup.mem_top _)
    (AddSubgroup.mem_iSup_of_mem 1 (AddSubgroup.mem_iSup_of_mem one_ne_zero
      (by rw [h]; exact AddSubgroup.mem_top _))))

/-- In a graded category, `f` of degree `d` in `Mor(X, Y)` has degree `d + 2` in `Mor(X{0}, Y{2})`.
Fails under the sign flip `d + m₁ - m₂`.
Catalogue: qt-def-graded-category. -/
theorem GradedShiftCategory.shiftHom_mem_add_two (G : GradedShiftCategory C) {X Y : C} (f : X ⟶ Y)
    (d : ℤ) (hf : f ∈ G.homDeg X Y d) :
    G.shiftHom 0 2 X Y f ∈ G.homDeg (G.shift 0 X) (G.shift 2 Y) (d + 2) := by
  have h := (G.shiftHom_mem_iff 0 2 f d).2 hf
  simpa [HomGrading.shiftedDegree] using h

/-- In the upgrade of the concentrated grading, `𝟙 X` read in `Mor(X{0}, X{2})` has degree `2`.
Fails under the sign flip `d + m₁ - m₂` and under a shift recorded as `O{-m}`.
Catalogue: qt-con-upgrading-a-category-with-graded-hom-groups-to-a-graded-cate. -/
theorem upgrade_id_mem_two (X : C) :
    (show (⟨X, 0⟩ : FormalShift C) ⟶ ⟨X, 2⟩ from 𝟙 X) ∈
      (concentrated (C := C)).upgrade.homDeg ⟨X, 0⟩ ⟨X, 2⟩ 2 := by
  show 𝟙 X ∈ concentrated.homDeg X X (2 - HomGrading.shiftedDegree 0 0 2)
  rw [concentrated, (exists_homGrading_concentrated (C := C)).choose_spec]
  simp [HomGrading.shiftedDegree]

/-- Non-instance: if `𝟙 X ≠ 0`, `𝟙 X : X{0} → X{2}` in the upgrade of the concentrated grading is
not of degree `-2`. Fails under the sign flip and under a shift recorded as `O{-m}`.
Catalogue: qt-con-upgrading-a-category-with-graded-hom-groups-to-a-graded-cate. -/
theorem upgrade_id_not_mem_neg_two (X : C) (hX : 𝟙 X ≠ 0) :
    (show (⟨X, 0⟩ : FormalShift C) ⟶ ⟨X, 2⟩ from 𝟙 X) ∉
      (concentrated (C := C)).upgrade.homDeg ⟨X, 0⟩ ⟨X, 2⟩ (-2) := by
  show 𝟙 X ∉ concentrated.homDeg X X (-2 - HomGrading.shiftedDegree 0 0 2)
  rw [concentrated, (exists_homGrading_concentrated (C := C)).choose_spec]
  simpa [HomGrading.shiftedDegree] using hX

/-- Agreement: a `1 × 1` matrix `[f]` is homogeneous of degree `d` in `Mat(C)` iff `f` is of
degree `d` in `C`. Fails if the matrix degree is the negative of the entries' degree.
Catalogue: qt-def-grading-on-mat-c-and-on-complexes-kom-c-kom-mat-c. -/
theorem mat_embedding_mem_homDeg_iff (A : ∀ X Y : C, ℤ → AddSubgroup (X ⟶ Y)) {X Y : C}
    (f : X ⟶ Y) (d : ℤ) :
    (Mat_.embedding C).map f ∈ Mat_.homDeg A _ _ d ↔ f ∈ A X Y d :=
  ⟨fun h => h PUnit.unit PUnit.unit, fun h _ _ => h⟩

/-- The identity matrix of `Mat(C)` is homogeneous of degree `0`.
Catalogue: qt-def-grading-on-mat-c-and-on-complexes-kom-c-kom-mat-c. -/
theorem mat_id_mem_homDeg (G : HomGrading C) (M : Mat_ C) : 𝟙 M ∈ Mat_.homDeg G.homDeg M M 0 := by
  show ∀ i j, (𝟙 M : M ⟶ M) i j ∈ G.homDeg (M.X i) (M.X j) 0
  intro i j
  by_cases h : i = j
  · subst h; simpa using G.id_mem (M.X i)
  · rw [Mat_.id_apply_of_ne _ _ _ h]; exact zero_mem _

/-- The identity of a complex over `Mat(C)` is homogeneous of degree `0` in `Kom(Mat(C))`. Fails if
the component `f^r` is required to have degree `d + r`.
Catalogue: qt-def-grading-on-mat-c-and-on-complexes-kom-c-kom-mat-c. -/
theorem kom_id_mem_homDeg (G : HomGrading C) (K : CochainComplex (Mat_ C) ℤ) :
    𝟙 K ∈ CochainComplex.homDeg (Mat_.homDeg G.homDeg) K K 0 := fun r => by
  rw [HomologicalComplex.id_f]; exact mat_id_mem_homDeg G (K.X r)

/-- In `Kom(C)`, composing chain maps of degrees `a` and `b` gives degree `a + b`. Fails if the
component `f^r` is required to have degree `d + r`.
Catalogue: qt-def-grading-on-mat-c-and-on-complexes-kom-c-kom-mat-c. -/
theorem kom_comp_mem_homDeg (G : HomGrading C) {K L M : CochainComplex C ℤ} {φ : K ⟶ L}
    {ψ : L ⟶ M} {a b : ℤ} (hφ : φ ∈ CochainComplex.homDeg G.homDeg K L a)
    (hψ : ψ ∈ CochainComplex.homDeg G.homDeg L M b) :
    φ ≫ ψ ∈ CochainComplex.homDeg G.homDeg K M (a + b) := fun r => by
  rw [HomologicalComplex.comp_f]; exact G.comp_mem (hφ r) (hψ r)

end BarNatanGradingSanity

namespace BarNatanGradingSanity

open Polynomial

/-- The polynomials whose coefficients vanish at every exponent in `s`. -/
def coeffVanish (s : Set ℕ) : AddSubgroup ℤ[X] where
  carrier := {p | ∀ n ∈ s, p.coeff n = 0}
  zero_mem' _ _ := coeff_zero _
  add_mem' hp hq n hn := by rw [coeff_add, hp n hn, hq n hn, add_zero]
  neg_mem' hp n hn := by rw [coeff_neg, hp n hn, neg_zero]

/-- The grading of `ℤ[x]` by degree, `deg x = 1`, as a grading of the Hom group of the one-object
preadditive category `SingleObj ℤ[x]` (`f ≫ g = g * f`): degree `d` is `ℤ xᵈ`, zero for `d < 0`. -/
def polyHomGrading : HomGrading (SingleObj ℤ[X]) where
  homDeg _ _ d := coeffVanish {n | (n : ℤ) ≠ d}
  iSupIndep_homDeg _ _ := iSupIndep_def.2 fun i => by
    have hle : (⨆ j, ⨆ (_ : j ≠ i), coeffVanish {n : ℕ | (n : ℤ) ≠ j}) ≤
        coeffVanish {n | (n : ℤ) = i} :=
      iSup₂_le fun j hj p hp n hn => hp n (by simp only [Set.mem_ofPred_eq] at hn ⊢; omega)
    refine AddSubgroup.disjoint_def.2 fun {p} hp hp' => Polynomial.ext fun n => ?_
    by_cases hn : (n : ℤ) = i
    · exact hle hp' n hn
    · exact hp n hn
  iSup_homDeg _ _ := eq_top_iff.2 fun p _ => by
    rw [p.as_sum_support]
    refine AddSubgroup.sum_mem _ fun i _ => AddSubgroup.mem_iSup_of_mem (i : ℤ) fun n hn => ?_
    rw [coeff_monomial, if_neg (by simp only [Set.mem_ofPred_eq] at hn; omega)]
  comp_mem {_ _ _ f g a b} hf hg n hn := by
    show Polynomial.coeff (@HMul.hMul ℤ[X] ℤ[X] ℤ[X] _ g f) n = 0
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    by_cases hb : (x.1 : ℤ) = b
    · rw [hf x.2 (by simp only [Set.mem_ofPred_eq] at hn ⊢; omega), mul_zero]
    · rw [hg x.1 hb, zero_mul]
  id_mem _ n hn := by
    show (1 : ℤ[X]).coeff n = 0
    rw [coeff_one, if_neg (by simp only [Set.mem_ofPred_eq] at hn; omega)]

/-- Bar-Natan's upgrade of `polyHomGrading`: the graded category with objects `⋆{m}`. -/
def polyUpgrade : GradedShiftCategory (FormalShift (SingleObj ℤ[X])) :=
  polyHomGrading.upgrade

/-- The object `⋆{1}` of the upgrade of `ℤ[x]`. -/
def polyFormalShift : FormalShift (SingleObj ℤ[X]) := ⟨SingleObj.star ℤ[X], 1⟩

/-- `x` read in `Mor(⋆{0}, ⋆{2})` of the upgrade of `ℤ[x]` has degree `1 + 2 = 3`, not `1`. Fails
under the sign flip `d + m₁ - m₂` and if the upgrade forgets the shifts.
Catalogue: qt-con-upgrading-a-category-with-graded-hom-groups-to-a-graded-cate. -/
theorem polyUpgrade_X_mem :
    (show (⟨SingleObj.star _, 0⟩ : FormalShift (SingleObj ℤ[X])) ⟶ ⟨SingleObj.star _, 2⟩ from
      (X : ℤ[X])) ∈ polyUpgrade.homDeg ⟨SingleObj.star _, 0⟩ ⟨SingleObj.star _, 2⟩ 3 ∧
    (show (⟨SingleObj.star _, 0⟩ : FormalShift (SingleObj ℤ[X])) ⟶ ⟨SingleObj.star _, 2⟩ from
      (X : ℤ[X])) ∉ polyUpgrade.homDeg ⟨SingleObj.star _, 0⟩ ⟨SingleObj.star _, 2⟩ 1 := by
  refine ⟨fun n hn => ?_, fun h => ?_⟩
  · change (X : ℤ[X]).coeff n = 0
    rw [coeff_X, if_neg]
    simp only [Set.mem_ofPred_eq, HomGrading.shiftedDegree] at hn
    omega
  · have := h 1 (by simp [HomGrading.shiftedDegree])
    simp at this

/-- Property (1) is a graded Abelian group in Mathlib's sense: for each `X`, `Y`, the two fields
`iSupIndep_homDeg` and `iSup_homDeg` together say `DirectSum.IsInternal (G.homDeg X Y)`.
Catalogue: qt-def-graded-category. -/
theorem HomGrading.isInternal_iff {C : Type*} [Category C] [Preadditive C] (G : HomGrading C)
    (X Y : C) :
    (iSupIndep (G.homDeg X Y) ∧ ⨆ d, G.homDeg X Y d = ⊤) ↔ DirectSum.IsInternal (G.homDeg X Y) := by
  rw [← iSupIndep_map_orderIso_iff AddSubgroup.toIntSubmodule,
    ← AddSubgroup.toIntSubmodule.injective.eq_iff,
    OrderIso.map_iSup, OrderIso.map_top]
  exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).symm

/-- Inside the printed domain: `End(⋆) = ℤ[x]` is the internal direct sum of its homogeneous
parts `ℤ xᵈ`. Fails if the internal direct sum is weakened to a spanning family of subgroups.
Catalogue: qt-def-graded-category. -/
theorem polyHomGrading_isInternal :
    DirectSum.IsInternal (polyHomGrading.homDeg (SingleObj.star ℤ[X]) (SingleObj.star ℤ[X])) :=
  (HomGrading.isInternal_iff _ _ _).1
    ⟨polyHomGrading.iSupIndep_homDeg _ _, polyHomGrading.iSup_homDeg _ _⟩

/-- At the edge: the grading concentrated in degree `0` makes every Hom group internal, with one
summand. Fails if the internal direct sum is weakened to a spanning family of subgroups.
Catalogue: qt-def-graded-category. -/
theorem concentrated_isInternal {C : Type*} [Category C] [Preadditive C] (X Y : C) :
    DirectSum.IsInternal ((concentrated (C := C)).homDeg X Y) :=
  (HomGrading.isInternal_iff _ _ _).1
    ⟨concentrated.iSupIndep_homDeg _ _, concentrated.iSup_homDeg _ _⟩

/-- The formal direct sum `⋆ ⊕ ⋆` in `Mat(SingleObj ℤ[x])`. -/
def polyPair : Mat_ (SingleObj ℤ[X]) := ⟨Fin 2, fun _ => SingleObj.star ℤ[X]⟩

/-- The `2 × 2` matrix over `ℤ[x]` with entries `a`, `b`, `c`, `d`, as an endomorphism of
`⋆ ⊕ ⋆` in `Mat(SingleObj ℤ[x])`. -/
def polyMatrix (a b c d : ℤ[X]) : polyPair ⟶ polyPair := fun i j => ![![a, b], ![c, d]] i j

/-- Over the graded ring `ℤ[x]`, the matrix with entries `x, 2x, 0, -x` is homogeneous of degree
`1` and not of degree `-1`, and the matrix with entries `x, 1, 0, x` has no degree: its entries
`x` and `1` are homogeneous of the different degrees `1` and `0`. -/
theorem mat_polyMatrix_mem_homDeg :
    polyMatrix X (2 * X) 0 (-X) ∈ Mat_.homDeg polyHomGrading.homDeg polyPair polyPair 1 ∧
      polyMatrix X (2 * X) 0 (-X) ∉ Mat_.homDeg polyHomGrading.homDeg polyPair polyPair (-1) ∧
      ∀ d, polyMatrix X 1 0 X ∉ Mat_.homDeg polyHomGrading.homDeg polyPair polyPair d := by
  refine ⟨fun i j n hn => ?_, fun h => ?_, fun d h => ?_⟩
  · simp only [Set.mem_ofPred_eq] at hn
    have hn1 : n ≠ 1 := fun h1 => hn (by simp [h1])
    fin_cases i <;> fin_cases j <;>
      simp [polyMatrix, coeff_X, hn1.symm]
  · have := h (0 : Fin 2) (0 : Fin 2) 1 (by simp)
    simp [polyMatrix] at this
  · have h1 := h (0 : Fin 2) (0 : Fin 2) 1
    have h2 := h (0 : Fin 2) (1 : Fin 2) 0
    simp only [polyMatrix, Set.mem_ofPred_eq] at h1 h2
    by_cases hd : d = 1
    · subst hd
      have := h2 (by simp)
      simp at this
    · have := h1 (by simpa using Ne.symm hd)
      simp at this

/-- The complex over `SingleObj ℤ[x]` with the object `⋆` in every degree and zero
differentials. -/
def polyComplex : CochainComplex (SingleObj ℤ[X]) ℤ where
  X _ := SingleObj.star ℤ[X]
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp

/-- The endomorphism of `polyComplex` whose component in degree `r` is multiplication by the
polynomial `p r`. -/
def polyChainMap (p : ℤ → ℤ[X]) : polyComplex ⟶ polyComplex where
  f r := p r
  comm' i j _ := by
    change p i ≫ (0 : SingleObj.star ℤ[X] ⟶ SingleObj.star ℤ[X]) =
      (0 : SingleObj.star ℤ[X] ⟶ SingleObj.star ℤ[X]) ≫ p j
    rw [Limits.comp_zero, Limits.zero_comp]

/-- Over the graded ring `ℤ[x]`, the chain map with every component `x` is homogeneous of degree
`1` and not of degree `0`, and the chain map with component `x` in degree `0` and `1` elsewhere
has no degree: its components are homogeneous, but of the different degrees `1` and `0`. -/
theorem kom_polyChainMap_mem_homDeg :
    polyChainMap (fun _ => X) ∈
        CochainComplex.homDeg polyHomGrading.homDeg polyComplex polyComplex 1 ∧
      polyChainMap (fun _ => X) ∉
        CochainComplex.homDeg polyHomGrading.homDeg polyComplex polyComplex 0 ∧
      ∀ d, polyChainMap (fun r => if r = 0 then X else 1) ∉
        CochainComplex.homDeg polyHomGrading.homDeg polyComplex polyComplex d := by
  refine ⟨fun r n hn => ?_, fun h => ?_, fun d h => ?_⟩
  · simp only [Set.mem_ofPred_eq] at hn
    have hn1 : n ≠ 1 := fun h1 => hn (by simp [h1])
    simp [polyChainMap, coeff_X, hn1.symm]
  · have := h 0 1 (by simp)
    simp [polyChainMap] at this
  · have h1 := h 0 1
    have h2 := h 1 0
    simp only [polyChainMap, Set.mem_ofPred_eq] at h1 h2
    by_cases hd : d = 1
    · subst hd
      have := h2 (by simp)
      simp at this
    · have := h1 (by simpa using Ne.symm hd)
      simp at this

end BarNatanGradingSanity

namespace BarNatanGradingSanity

/-- In `FormalShift (SingleObj R)` every Hom group is `R`, and `eqToHom` is `1`. -/
theorem eqToHom_formalShift_singleObj {R : Type} [Ring R] {P Q : FormalShift (SingleObj R)}
    (h : P = Q) : (eqToHom h : R) = 1 := by
  subst h; rfl

/-- Coherence with `O{0} = O`: on `FormalShift (SingleObj (ℤ × ℤ))` every graded category reads
`f` in `Mor(O{0}, O{0})` as `f` itself, so there is none with `shiftHom 0 0 (1, 0) = (0, 1)`.
Fails if `shiftHom` is free data (the swap `(p, q) ↦ (q, p)` respects every other field).
Catalogue: qt-def-graded-category. -/
theorem GradedShiftCategory.shiftHom_zero_zero_prod :
    ∀ (G : GradedShiftCategory (FormalShift (SingleObj (ℤ × ℤ))))
      (X : FormalShift (SingleObj (ℤ × ℤ))) (f : X ⟶ X),
      (G.shiftHom 0 0 X X f : ℤ × ℤ) = (f : ℤ × ℤ) := by
  intro G X f
  rw [G.shiftHom_zero, eqToHom_formalShift_singleObj, eqToHom_formalShift_singleObj]
  exact (@mul_one (ℤ × ℤ) _ _).trans (@one_mul (ℤ × ℤ) _ _)

/-- Coherence with `O{1 + (-1)} = O{-1}{1}`: on `FormalShift (SingleObj (ℤ × ℤ))`, `f` read in
`Mor(O{0}, O{0})` is `f` read in `Mor(O{-1}, O{0})` and then in `Mor(O{-1}{1}, O{0}{0})`. Fails if
`shiftHom` is free data (`f ↦ u_a * f * u_b`, `u_1 = (-1, 1)`, else `1`: opposite signs at
`(1, 0)`).
Catalogue: qt-def-graded-category. -/
theorem GradedShiftCategory.shiftHom_add_prod :
    ∀ (G : GradedShiftCategory (FormalShift (SingleObj (ℤ × ℤ))))
      (X : FormalShift (SingleObj (ℤ × ℤ))) (f : X ⟶ X),
      (G.shiftHom 0 0 X X f : ℤ × ℤ) =
        (G.shiftHom 1 0 (G.shift (-1) X) (G.shift 0 X) (G.shiftHom (-1) 0 X X f) : ℤ × ℤ) := by
  intro G X f
  have h := G.shiftHom_add 1 (-1) 0 0 X X f
  rw [eqToHom_formalShift_singleObj, eqToHom_formalShift_singleObj] at h
  exact h.trans ((@mul_one (ℤ × ℤ) _ _).trans (@one_mul (ℤ × ℤ) _ _))

end BarNatanGradingSanity

namespace BarNatanGradingSanity

open Polynomial

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The grading shift of the upgrade on the formal symbols: `O{m}{n} = O{m + n}`. Fails under a
shift recorded as `O{m - n}`.
Catalogue: qt-con-upgrading-a-category-with-graded-hom-groups-to-a-graded-cate. -/
theorem upgrade_shift (G : HomGrading C) (O : C) (m n : ℤ) :
    G.upgrade.shift n (⟨O, m⟩ : FormalShift C) = ⟨O, m + n⟩ :=
  rfl

/-- Every object of the upgrade is a shift `O{0}{m}` of an object `O{0}` coming from `C`, for one
object `O` and one integer `m`.
Catalogue: qt-con-upgrading-a-category-with-graded-hom-groups-to-a-graded-cate. -/
theorem upgrade_existsUnique_shift (G : HomGrading C) (X : FormalShift C) :
    ∃! p : C × ℤ, X = G.upgrade.shift p.2 (⟨p.1, 0⟩ : FormalShift C) := by
  refine ⟨(X.obj, X.shift), FormalShift.ext rfl (zero_add _).symm, ?_⟩
  rintro ⟨O, m⟩ h
  have h1 : X.obj = O := congrArg FormalShift.obj h
  have h2 : X.shift = 0 + m := congrArg FormalShift.shift h
  exact Prod.ext h1.symm (by simpa using h2.symm)

/-- The grading shift of the upgrade is a free action of `ℤ` on the objects: `O{m}{n} = O{m}`
only for `n = 0`, so the symbols `O{m}` for different `m` are different objects.
Catalogue: qt-con-upgrading-a-category-with-graded-hom-groups-to-a-graded-cate. -/
theorem upgrade_shift_eq_self_iff (G : HomGrading C) (X : FormalShift C) (n : ℤ) :
    G.upgrade.shift n X = X ↔ n = 0 := by
  constructor
  · intro h
    have h2 : X.shift + n = X.shift := congrArg FormalShift.shift h
    omega
  · rintro rfl
    exact G.upgrade.shift_zero X

/-- The morphisms of the upgrade are those of `C`: reading `f` in `Mor(O₁{a}, O₂{b})` does not
change it, and composition and identities are those of `C`.
Catalogue: qt-con-upgrading-a-category-with-graded-hom-groups-to-a-graded-cate. -/
theorem upgrade_shiftHom_apply (G : HomGrading C) (a b : ℤ) (X Y : FormalShift C) (f : X ⟶ Y) :
    (G.upgrade.shiftHom a b X Y f : X.obj ⟶ Y.obj) = (f : X.obj ⟶ Y.obj) :=
  rfl

/-- The degree rule of the upgrade, for every grading and all shifts: `f` has degree `d` in
`Mor_C(O₁, O₂)` exactly when, read in `Mor(O₁{m₁}, O₂{m₂})`, it has degree `d + m₂ - m₁`.
Catalogue: qt-con-upgrading-a-category-with-graded-hom-groups-to-a-graded-cate. -/
theorem upgrade_mem_homDeg_iff (G : HomGrading C) {O₁ O₂ : C} (m₁ m₂ d : ℤ) (f : O₁ ⟶ O₂) :
    (show (⟨O₁, m₁⟩ : FormalShift C) ⟶ ⟨O₂, m₂⟩ from f) ∈
        G.upgrade.homDeg ⟨O₁, m₁⟩ ⟨O₂, m₂⟩ (d + m₂ - m₁) ↔ f ∈ G.homDeg O₁ O₂ d := by
  show f ∈ G.homDeg O₁ O₂ (d + m₂ - m₁ - HomGrading.shiftedDegree 0 m₁ m₂) ↔ _
  have h : d + m₂ - m₁ - HomGrading.shiftedDegree 0 m₁ m₂ = d := by
    simp only [HomGrading.shiftedDegree]; ring
  rw [h]

/-- The category `C` sits in its upgrade as the objects `O{0}`, with the same morphisms in the
same degrees.
Catalogue: qt-con-upgrading-a-category-with-graded-hom-groups-to-a-graded-cate. -/
theorem upgrade_mem_homDeg_zero_iff (G : HomGrading C) {O₁ O₂ : C} (d : ℤ) (f : O₁ ⟶ O₂) :
    (show (⟨O₁, 0⟩ : FormalShift C) ⟶ ⟨O₂, 0⟩ from f) ∈ G.upgrade.homDeg ⟨O₁, 0⟩ ⟨O₂, 0⟩ d ↔
      f ∈ G.homDeg O₁ O₂ d := by
  have h := upgrade_mem_homDeg_iff G 0 0 d f
  simpa using h

/-- In the upgrade of `ℤ[x]` the object `⋆{1}` shifted by `2` is `⋆{3}`, not `⋆{-1}`; and
`⋆{1}`, `⋆{3}` are different objects with the same endomorphisms `ℤ[x]`.
Catalogue: qt-con-upgrading-a-category-with-graded-hom-groups-to-a-graded-cate. -/
theorem polyUpgrade_shift_two :
    polyUpgrade.shift 2 polyFormalShift = ⟨SingleObj.star ℤ[X], 3⟩ ∧
      polyUpgrade.shift 2 polyFormalShift ≠ ⟨SingleObj.star ℤ[X], -1⟩ ∧
      polyUpgrade.shift 2 polyFormalShift ≠ polyFormalShift := by
  refine ⟨rfl, fun h => ?_, fun h => ?_⟩
  · have h2 : (1 : ℤ) + 2 = -1 := congrArg FormalShift.shift h
    omega
  · have h2 : (1 : ℤ) + 2 = 1 := congrArg FormalShift.shift h
    omega

/-- In the upgrade of `ℤ[x]`, the monomial `xⁿ` read in `Mor(⋆{m₁}, ⋆{m₂})` has degree
`n + m₂ - m₁` and no other degree.
Catalogue: qt-con-upgrading-a-category-with-graded-hom-groups-to-a-graded-cate. -/
theorem polyUpgrade_X_pow_mem_iff (n : ℕ) (m₁ m₂ e : ℤ) :
    (show (⟨SingleObj.star _, m₁⟩ : FormalShift (SingleObj ℤ[X])) ⟶ ⟨SingleObj.star _, m₂⟩ from
      (X ^ n : ℤ[X])) ∈ polyUpgrade.homDeg ⟨SingleObj.star _, m₁⟩ ⟨SingleObj.star _, m₂⟩ e ↔
      e = n + m₂ - m₁ := by
  constructor
  · intro h
    by_contra hne
    have := h n (by simp only [Set.mem_ofPred_eq, HomGrading.shiftedDegree]; omega)
    simp at this
  · rintro rfl j hj
    change (X ^ n : ℤ[X]).coeff j = 0
    rw [coeff_X_pow, if_neg]
    simp only [Set.mem_ofPred_eq, HomGrading.shiftedDegree] at hj
    omega

end BarNatanGradingSanity

namespace BarNatanGradingSanity

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- In a graded category the integers act on the objects: the shift by `-m` undoes the shift by
`m`, so every shift is a bijection of the objects.
Catalogue: qt-def-graded-category. -/
theorem GradedShiftCategory.shift_neg_shift (G : GradedShiftCategory C) (m : ℤ) (X : C) :
    G.shift (-m) (G.shift m X) = X ∧ G.shift m (G.shift (-m) X) = X := by
  constructor
  · rw [← G.shift_add, neg_add_cancel, G.shift_zero]
  · rw [← G.shift_add, add_neg_cancel, G.shift_zero]

/-- In a graded category, shifting source and target by the same `m` keeps the degrees:
`f` has degree `d` in `Mor(O₁, O₂)` exactly when it has degree `d` in `Mor(O₁{m}, O₂{m})`.
Fails if the two shifts enter the degree with the same sign.
Catalogue: qt-def-graded-category. -/
theorem GradedShiftCategory.shiftHom_mem_same (G : GradedShiftCategory C) (m : ℤ) {X Y : C}
    (f : X ⟶ Y) (d : ℤ) :
    G.shiftHom m m X Y f ∈ G.homDeg (G.shift m X) (G.shift m Y) d ↔ f ∈ G.homDeg X Y d := by
  have h := G.shiftHom_mem_iff m m f d
  simpa [HomGrading.shiftedDegree] using h

/-- In a graded category, a morphism of degree `d` read in `Mor(O₁{m}, O₂)` has degree `d - m`:
shifting the source lowers the degree. Fails under the sign flip `d + m₁ - m₂`.
Catalogue: qt-def-graded-category. -/
theorem GradedShiftCategory.shiftHom_mem_source (G : GradedShiftCategory C) (m : ℤ) {X Y : C}
    (f : X ⟶ Y) (d : ℤ) (hf : f ∈ G.homDeg X Y d) :
    G.shiftHom m 0 X Y f ∈ G.homDeg (G.shift m X) (G.shift 0 Y) (d - m) := by
  have h := (G.shiftHom_mem_iff m 0 f d).2 hf
  simpa [HomGrading.shiftedDegree] using h

end BarNatanGradingSanity

namespace BarNatanGradingSanity

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- In a category with graded morphism groups an equality of objects, read as a morphism, has
degree `0`. -/
theorem HomGrading.eqToHom_mem (G : HomGrading C) {X Y : C} (h : X = Y) :
    eqToHom h ∈ G.homDeg X Y 0 := by
  subst h
  exact G.id_mem X

/-- A nonzero morphism of a category with graded morphism groups has at most one degree. -/
theorem HomGrading.eq_of_mem_of_mem (G : HomGrading C) {X Y : C} {f : X ⟶ Y} (hf : f ≠ 0)
    {d e : ℤ} (hd : f ∈ G.homDeg X Y d) (he : f ∈ G.homDeg X Y e) : d = e := by
  by_contra hde
  exact hf ((AddSubgroup.disjoint_def.1 (G.iSupIndep_homDeg X Y d)) hd
    (AddSubgroup.mem_iSup_of_mem e (AddSubgroup.mem_iSup_of_mem (Ne.symm hde) he)))

/-- The identity of `O` read in `Mor(O, O{m})`. -/
def toShift (G : GradedShiftCategory C) (m : ℤ) (X : C) : X ⟶ G.shift m X :=
  eqToHom (G.shift_zero X).symm ≫ G.shiftHom 0 m X X (𝟙 X)

/-- The identity of `O` read in `Mor(O{m}, O)`. -/
def fromShift (G : GradedShiftCategory C) (m : ℤ) (X : C) :
    G.shift m X ⟶ X :=
  G.shiftHom m 0 X X (𝟙 X) ≫ eqToHom (G.shift_zero X)

/-- In a graded category the identity of `O` read in `Mor(O, O{m})` is an isomorphism from `O`
to `O{m}`: its inverse is the identity of `O` read in `Mor(O{m}, O)`.
Catalogue: qt-def-graded-category. -/
theorem GradedShiftCategory.toShift_comp_fromShift (G : GradedShiftCategory C) (m : ℤ) (X : C) :
    toShift G m X ≫ fromShift G m X = 𝟙 X ∧ fromShift G m X ≫ toShift G m X = 𝟙 (G.shift m X) := by
  constructor
  · have h : G.shiftHom 0 m X X (𝟙 X) ≫ G.shiftHom m 0 X X (𝟙 X) = 𝟙 (G.shift 0 X) := by
      rw [← G.shiftHom_comp 0 m 0 (𝟙 X) (𝟙 X), Category.comp_id, G.shiftHom_id]
    simp only [toShift, fromShift, Category.assoc]
    rw [reassoc_of% h, eqToHom_trans, eqToHom_refl]
  · have h : G.shiftHom m 0 X X (𝟙 X) ≫ G.shiftHom 0 m X X (𝟙 X) = 𝟙 (G.shift m X) := by
      rw [← G.shiftHom_comp m 0 m (𝟙 X) (𝟙 X), Category.comp_id, G.shiftHom_id]
    simp only [toShift, fromShift, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact h

/-- In a graded category the isomorphism from `O` to `O{m}` has degree `m`.
Catalogue: qt-def-graded-category. -/
theorem GradedShiftCategory.toShift_mem (G : GradedShiftCategory C) (m : ℤ) (X : C) :
    toShift G m X ∈ G.homDeg X (G.shift m X) m := by
  have h1 : G.shiftHom 0 m X X (𝟙 X) ∈ G.homDeg (G.shift 0 X) (G.shift m X) m := by
    have h := (G.shiftHom_mem_iff 0 m (𝟙 X) 0).2 (G.id_mem X)
    simpa [HomGrading.shiftedDegree] using h
  have h2 := G.comp_mem (HomGrading.eqToHom_mem G.toHomGrading (G.shift_zero X).symm) h1
  rwa [zero_add] at h2

/-- In a graded category the identification of `Mor(O₁, O₂)` with `Mor(O₁{a}, O₂{b})` is not
free data: `f` read in `Mor(O₁{a}, O₂{b})` is `f` composed with the identity of `O₁` read in
`Mor(O₁{a}, O₁)` and the identity of `O₂` read in `Mor(O₂, O₂{b})`.
Catalogue: qt-def-graded-category. -/
theorem GradedShiftCategory.shiftHom_eq_fromShift_comp_toShift (G : GradedShiftCategory C)
    (a b : ℤ) {X Y : C} (f : X ⟶ Y) :
    G.shiftHom a b X Y f = fromShift G a X ≫ f ≫ toShift G b Y := by
  have h1 : G.shiftHom a b X Y f =
      G.shiftHom a 0 X X (𝟙 X) ≫ G.shiftHom 0 0 X Y f ≫ G.shiftHom 0 b Y Y (𝟙 Y) := by
    rw [← G.shiftHom_comp 0 0 b f (𝟙 Y), ← G.shiftHom_comp a 0 b (𝟙 X) (f ≫ 𝟙 Y),
      Category.comp_id, Category.id_comp]
  rw [h1, G.shiftHom_zero]
  simp only [toShift, fromShift, Category.assoc]

/-- Where the printed equality `Mor(O₁{a}, O₂{b}) = Mor(O₁, O₂)` holds on the nose, the shifts
agree: if `O₁{a} = O₁`, `O₂{b} = O₂` and a nonzero morphism `f` of some degree is read in
`Mor(O₁{a}, O₂{b})` as `f` itself, then `a = b`.
Catalogue: qt-def-graded-category. -/
theorem GradedShiftCategory.eq_of_shiftHom_eq_eqToHom (G : GradedShiftCategory C) (a b : ℤ)
    {X Y : C} (hX : G.shift a X = X) (hY : G.shift b Y = Y) {f : X ⟶ Y} (hf : f ≠ 0) {d : ℤ}
    (hd : f ∈ G.homDeg X Y d)
    (h : G.shiftHom a b X Y f = eqToHom hX ≫ f ≫ eqToHom hY.symm) : a = b := by
  have h1 : G.shiftHom a b X Y f ∈ G.homDeg (G.shift a X) (G.shift b Y) (d + b - a) :=
    (G.shiftHom_mem_iff a b f d).2 hd
  have h2 : G.shiftHom a b X Y f ∈ G.homDeg (G.shift a X) (G.shift b Y) (0 + (d + 0)) := by
    rw [h]
    exact G.comp_mem (HomGrading.eqToHom_mem G.toHomGrading hX)
      (G.comp_mem hd (HomGrading.eqToHom_mem G.toHomGrading hY.symm))
  have h0 : G.shiftHom a b X Y f ≠ 0 := fun h0 =>
    hf ((G.shiftHom a b X Y).injective (h0.trans (map_zero _).symm))
  have := HomGrading.eq_of_mem_of_mem G.toHomGrading h0 h1 h2
  omega

/-- The comparison functor from the upgrade of the graded morphism groups of a graded category
to the category itself: the symbol `O{m}` goes to the shift of `O` by `m`, and a morphism `f` to
`f` read in `Mor(O₁{m₁}, O₂{m₂})`. -/
def fromUpgrade (G : GradedShiftCategory C) : FormalShift C ⥤ C where
  obj X := G.shift X.shift X.obj
  map {X Y} f := G.shiftHom X.shift Y.shift X.obj Y.obj f
  map_id X := G.shiftHom_id X.shift X.obj
  map_comp {X Y Z} f g := G.shiftHom_comp X.shift Y.shift Z.shift f g

/-- Every graded category is the upgrade of its graded morphism groups, up to an equivalence of
categories that commutes with the grading shifts and preserves the degrees of morphisms. So the
additive equivalences of the structure carry no more than the printed equality
`Mor(O₁{m₁}, O₂{m₂}) = Mor(O₁, O₂)` of the upgrade, where they are identities.
Catalogue: qt-def-graded-category. -/
theorem GradedShiftCategory.exists_isEquivalence_upgrade (G : GradedShiftCategory C) :
    ∃ F : FormalShift C ⥤ C, F.IsEquivalence ∧
      (∀ (k : ℤ) (X : FormalShift C),
        F.obj (G.toHomGrading.upgrade.shift k X) = G.shift k (F.obj X)) ∧
      ∀ (X Y : FormalShift C) (f : X ⟶ Y) (d : ℤ),
        F.map f ∈ G.homDeg (F.obj X) (F.obj Y) d ↔ f ∈ G.toHomGrading.upgrade.homDeg X Y d := by
  refine ⟨fromUpgrade G, ?_, ?_, ?_⟩
  · exact
      { faithful := ⟨fun h => (G.shiftHom _ _ _ _).injective h⟩
        full := ⟨fun f => ⟨(G.shiftHom _ _ _ _).symm f, (G.shiftHom _ _ _ _).apply_symm_apply f⟩⟩
        essSurj := ⟨fun Y => ⟨⟨Y, 0⟩, ⟨eqToIso (G.shift_zero Y)⟩⟩⟩ }
  · intro k X
    show G.shift (X.shift + k) X.obj = G.shift k (G.shift X.shift X.obj)
    rw [add_comm, G.shift_add]
  · intro X Y f d
    have h := G.shiftHom_mem_iff X.shift Y.shift (X := X.obj) (Y := Y.obj) f
      (d - HomGrading.shiftedDegree 0 X.shift Y.shift)
    have e : HomGrading.shiftedDegree (d - HomGrading.shiftedDegree 0 X.shift Y.shift)
        X.shift Y.shift = d := by
      simp only [HomGrading.shiftedDegree]; ring
    rw [e] at h
    exact h

omit [Category.{v} C] [Preadditive C] in
/-- A symbol `O{m}` exists for every object `O` and every integer `m`, negative ones included.
Catalogue: qt-con-upgrading-a-category-with-graded-hom-groups-to-a-graded-cate. -/
theorem formalShift_exists_eq (O : C) (m : ℤ) :
    ∃ X : FormalShift C, X.obj = O ∧ (X.shift : ℤ) = m :=
  ⟨⟨O, m⟩, rfl, rfl⟩

omit [Category.{v} C] [Preadditive C] in
/-- Two symbols are equal only if their objects and their shifts are: the symbols `O{m}` are
in bijection with the pairs of an object and an integer.
Catalogue: qt-con-upgrading-a-category-with-graded-hom-groups-to-a-graded-cate. -/
theorem formalShift_bijective :
    Function.Bijective fun p : C × ℤ => (⟨p.1, p.2⟩ : FormalShift C) :=
  ⟨fun _ _ h => Prod.ext (congrArg FormalShift.obj h) (congrArg FormalShift.shift h),
    fun X => ⟨(X.obj, X.shift), rfl⟩⟩

omit [Category.{v} C] [Preadditive C] in
/-- A symbol carries nothing beside its object and its shift: two symbols with the same object
and the same shift are the same symbol. Fails if a symbol records a second label, such as a
homological height.
Catalogue: qt-con-upgrading-a-category-with-graded-hom-groups-to-a-graded-cate. -/
theorem formalShift_eq_iff (X Y : FormalShift C) :
    X = Y ↔ X.obj = Y.obj ∧ X.shift = Y.shift :=
  FormalShift.ext_iff

omit [Category.{v} C] [Preadditive C] in
/-- A single object already gives infinitely many symbols. Fails if the shifts are read only up
to parity or are forgotten.
Catalogue: qt-con-upgrading-a-category-with-graded-hom-groups-to-a-graded-cate. -/
theorem formalShift_infinite [Nonempty C] : Infinite (FormalShift C) :=
  Infinite.of_injective (fun m : ℤ => (⟨Classical.arbitrary C, m⟩ : FormalShift C))
    fun _ _ h => congrArg FormalShift.shift h

/-- The shifts of one object are isomorphic in the upgrade, by the identity of the object, and
are different symbols for different shifts. Forgetting the shift would lose exactly this.
Catalogue: qt-con-upgrading-a-category-with-graded-hom-groups-to-a-graded-cate. -/
theorem formalShift_nonempty_iso_and_ne (O : C) (m n : ℤ) :
    Nonempty ((⟨O, m⟩ : FormalShift C) ≅ ⟨O, n⟩) ∧
      (m ≠ n → (⟨O, m⟩ : FormalShift C) ≠ ⟨O, n⟩) :=
  ⟨⟨{ hom := 𝟙 O
      inv := 𝟙 O
      hom_inv_id := Category.comp_id (𝟙 O)
      inv_hom_id := Category.comp_id (𝟙 O) }⟩, fun h e => h (congrArg FormalShift.shift e)⟩

end BarNatanGradingSanity

namespace BarNatanGradingSanity

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The entry `(i, j)` of a matrix of morphisms, as a homomorphism of groups. -/
def matEntry {M N : Mat_ C} (i : M.ι) (j : N.ι) : (M ⟶ N) →+ (M.X i ⟶ N.X j) where
  toFun f := f i j
  map_zero' := rfl
  map_add' _ _ := rfl

open Classical in
/-- The matrix with the morphism `g` at the place `(i, j)` and zero elsewhere. -/
def matSingle {M N : Mat_ C} (i : M.ι) (j : N.ι) : (M.X i ⟶ N.X j) →+ (M ⟶ N) where
  toFun g := fun i' j' =>
    if h : i' = i ∧ j' = j then
      eqToHom (congrArg M.X h.1) ≫ g ≫ eqToHom (congrArg N.X h.2.symm) else 0
  map_zero' := by
    ext i' j'
    by_cases h : i' = i ∧ j' = j
    · simp only [dif_pos h, zero_comp, comp_zero]; rfl
    · simp only [dif_neg h]; rfl
  map_add' g g' := by
    ext i' j'
    refine Eq.trans ?_ (Mat_.add_apply _ _ i' j').symm
    by_cases h : i' = i ∧ j' = j
    · simp only [dif_pos h, Preadditive.add_comp, Preadditive.comp_add]
    · simp only [dif_neg h, add_zero]

open Classical in
theorem matSingle_apply {M N : Mat_ C} (i : M.ι) (j : N.ι) (g : M.X i ⟶ N.X j) (i' : M.ι)
    (j' : N.ι) :
    matSingle i j g i' j' = if h : i' = i ∧ j' = j then
      eqToHom (congrArg M.X h.1) ≫ g ≫ eqToHom (congrArg N.X h.2.symm) else 0 :=
  rfl

/-- Every matrix is the sum of its entries placed in the matrix. -/
theorem mat_eq_sum_matSingle {M N : Mat_ C} (f : M ⟶ N) :
    f = ∑ i, ∑ j, matSingle i j (f i j) := by
  ext i' j'
  have h : (∑ i, ∑ j, matSingle i j (f i j)) i' j' =
      ∑ i, ∑ j, matSingle i j (f i j) i' j' := by
    have := map_sum (matEntry (M := M) (N := N) i' j') (fun i => ∑ j, matSingle i j (f i j))
      Finset.univ
    refine this.trans (Finset.sum_congr rfl fun i _ => ?_)
    exact map_sum (matEntry (M := M) (N := N) i' j') (fun j => matSingle i j (f i j)) Finset.univ
  rw [h, Finset.sum_eq_single i', Finset.sum_eq_single j']
  · rw [matSingle_apply, dif_pos ⟨rfl, rfl⟩, eqToHom_refl, eqToHom_refl, Category.id_comp,
      Category.comp_id]
  · intro j _ hj
    rw [matSingle_apply, dif_neg fun h => hj h.2.symm]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [matSingle_apply, dif_neg fun h => hi h.1.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- A matrix with one entry of degree `d` and zeros elsewhere has degree `d`. -/
theorem matSingle_mem_homDeg (G : HomGrading C) {M N : Mat_ C} (i : M.ι) (j : N.ι) (d : ℤ)
    {g : M.X i ⟶ N.X j} (hg : g ∈ G.homDeg (M.X i) (N.X j) d) :
    matSingle i j g ∈ Mat_.homDeg G.homDeg M N d := by
  intro i' j'
  rw [matSingle_apply]
  by_cases h : i' = i ∧ j' = j
  · obtain ⟨rfl, rfl⟩ := h
    rw [dif_pos ⟨rfl, rfl⟩, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact hg
  · rw [dif_neg h]
    exact zero_mem _

/-- Matrices of one degree meet the span of the matrices of the other degrees in zero. -/
theorem mat_iSupIndep_homDeg (G : HomGrading C) (M N : Mat_ C) :
    iSupIndep (Mat_.homDeg G.homDeg M N) := by
  intro d
  rw [AddSubgroup.disjoint_def]
  intro f hf hf'
  ext i j
  have h1 : f i j ∈ G.homDeg (M.X i) (N.X j) d := hf i j
  have h2 : f i j ∈ ⨆ e, ⨆ (_ : e ≠ d), G.homDeg (M.X i) (N.X j) e := by
    have hle : AddSubgroup.map (matEntry i j) (⨆ e, ⨆ (_ : e ≠ d), Mat_.homDeg G.homDeg M N e) ≤
        ⨆ e, ⨆ (_ : e ≠ d), G.homDeg (M.X i) (N.X j) e := by
      rw [AddSubgroup.map_iSup]
      refine iSup_mono fun e => ?_
      rw [AddSubgroup.map_iSup]
      refine iSup_mono fun _ => ?_
      rintro _ ⟨g, hg, rfl⟩
      exact hg i j
    exact hle ⟨f, hf', rfl⟩
  exact (AddSubgroup.disjoint_def.1 (G.iSupIndep_homDeg _ _ d)) h1 h2

/-- Every matrix of morphisms is a sum of matrices that have a degree. -/
theorem mat_iSup_homDeg (G : HomGrading C) (M N : Mat_ C) :
    ⨆ d, Mat_.homDeg G.homDeg M N d = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  rw [mat_eq_sum_matSingle f]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  have hg : f i j ∈ ⨆ d, G.homDeg (M.X i) (N.X j) d := by
    rw [G.iSup_homDeg]; exact AddSubgroup.mem_top _
  refine AddSubgroup.iSup_induction (G.homDeg (M.X i) (N.X j))
    (C := fun g => matSingle i j g ∈ ⨆ d, Mat_.homDeg G.homDeg M N d) hg ?_ ?_ ?_
  · intro d g hgd
    exact AddSubgroup.mem_iSup_of_mem d (matSingle_mem_homDeg G i j d hgd)
  · rw [map_zero]; exact zero_mem _
  · intro g g' hg hg'
    rw [map_add]; exact add_mem hg hg'

/-- The product of a matrix of degree `a` and a matrix of degree `b` has degree `a + b`. -/
theorem mat_comp_mem_homDeg (G : HomGrading C) {M N K : Mat_ C} {f : M ⟶ N} {g : N ⟶ K}
    {a b : ℤ} (hf : f ∈ Mat_.homDeg G.homDeg M N a) (hg : g ∈ Mat_.homDeg G.homDeg N K b) :
    f ≫ g ∈ Mat_.homDeg G.homDeg M K (a + b) := fun i k =>
  sum_mem fun j _ => G.comp_mem (hf i j) (hg j k)

/-- `Mat(C)` has graded morphism groups: the matrices all of whose entries have degree `d` are
the pieces of a grading of the morphism groups of `Mat(C)`, for which composition adds degrees
and identities have degree `0`. -/
theorem mat_exists_homGrading (G : HomGrading C) :
    ∃ H : HomGrading (Mat_ C), ∀ M N d, H.homDeg M N d = Mat_.homDeg G.homDeg M N d :=
  ⟨{ homDeg := Mat_.homDeg G.homDeg
     iSupIndep_homDeg := mat_iSupIndep_homDeg G
     iSup_homDeg := mat_iSup_homDeg G
     comp_mem := fun hf hg => mat_comp_mem_homDeg G hf hg
     id_mem := mat_id_mem_homDeg G }, fun _ _ _ => rfl⟩

/-- An equality of families of objects, read as a matrix on both sides of a matrix, transports
the entries. -/
theorem mat_eqToHom_comp_comp_eqToHom_apply {ι κ : Type} [Fintype ι] [Fintype κ]
    {X X' : ι → C} {Y Y' : κ → C} (h : X = X') (k : Y' = Y)
    (h' : (⟨ι, X⟩ : Mat_ C) = ⟨ι, X'⟩) (k' : (⟨κ, Y'⟩ : Mat_ C) = ⟨κ, Y⟩)
    (g : (⟨ι, X'⟩ : Mat_ C) ⟶ ⟨κ, Y'⟩) (i : ι) (j : κ) :
    (eqToHom h' ≫ g ≫ eqToHom k') i j =
      eqToHom (congrFun h i) ≫ g i j ≫ eqToHom (congrFun k j) := by
  subst h
  subst k
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The graded category `Mat(C)` of a graded category `C`: a matrix has degree `d` when all its
entries have, the grading shift acts summand by summand, and a matrix is read between shifted
objects entry by entry. -/
def matGraded (G : GradedShiftCategory C) : GradedShiftCategory (Mat_ C) where
  homDeg := Mat_.homDeg G.homDeg
  iSupIndep_homDeg := mat_iSupIndep_homDeg G.toHomGrading
  iSup_homDeg := mat_iSup_homDeg G.toHomGrading
  comp_mem := fun hf hg => mat_comp_mem_homDeg G.toHomGrading hf hg
  id_mem := mat_id_mem_homDeg G.toHomGrading
  shift m M := ⟨M.ι, fun i => G.shift m (M.X i)⟩
  shift_zero M := congrArg (fun Z => (⟨M.ι, Z⟩ : Mat_ C)) (funext fun i => G.shift_zero (M.X i))
  shift_add a b M :=
    congrArg (fun Z => (⟨M.ι, Z⟩ : Mat_ C)) (funext fun i => G.shift_add a b (M.X i))
  shiftHom a b M N :=
    { toFun := fun f i j => G.shiftHom a b (M.X i) (N.X j) (f i j)
      invFun := fun f i j => (G.shiftHom a b (M.X i) (N.X j)).symm (f i j)
      left_inv := fun f => by
        ext i j
        exact (G.shiftHom a b (M.X i) (N.X j)).symm_apply_apply (f i j)
      right_inv := fun f => by
        ext i j
        exact (G.shiftHom a b (M.X i) (N.X j)).apply_symm_apply (f i j)
      map_add' := fun f g => by
        ext i j
        exact (G.shiftHom a b (M.X i) (N.X j)).map_add (f i j) (g i j) }
  shiftHom_comp a b c {M N K} f g := by
    ext i k
    show G.shiftHom a c (M.X i) (K.X k) (∑ j, f i j ≫ g j k) =
      ∑ j, G.shiftHom a b (M.X i) (N.X j) (f i j) ≫ G.shiftHom b c (N.X j) (K.X k) (g j k)
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => G.shiftHom_comp a b c (f i j) (g j k)
  shiftHom_id a M := by
    ext i j
    show G.shiftHom a a (M.X i) (M.X j) ((𝟙 M : M ⟶ M) i j) =
      (𝟙 (⟨M.ι, fun i => G.shift a (M.X i)⟩ : Mat_ C) : _ ⟶ _) i j
    rw [Mat_.id_apply, Mat_.id_apply]
    by_cases h : i = j
    · subst h
      rw [dif_pos rfl, dif_pos rfl, eqToHom_refl, eqToHom_refl, G.shiftHom_id]
    · rw [dif_neg h, dif_neg h, map_zero]
  shiftHom_mem_iff a b {M N} f d :=
    ⟨fun h i j => (G.shiftHom_mem_iff a b (f i j) d).1 (h i j),
      fun h i j => (G.shiftHom_mem_iff a b (f i j) d).2 (h i j)⟩
  shiftHom_zero M N f := by
    ext i j
    refine Eq.trans ?_ (mat_eqToHom_comp_comp_eqToHom_apply
      (funext fun i => G.shift_zero (M.X i)) (funext fun j => (G.shift_zero (N.X j)).symm)
      _ _ f i j).symm
    exact G.shiftHom_zero (M.X i) (N.X j) (f i j)
  shiftHom_add a a' b b' M N f := by
    ext i j
    refine Eq.trans ?_ (mat_eqToHom_comp_comp_eqToHom_apply
      (funext fun i => G.shift_add a a' (M.X i)) (funext fun j => (G.shift_add b b' (N.X j)).symm)
      _ _ _ i j).symm
    exact G.shiftHom_add a a' b b' (M.X i) (N.X j) (f i j)

/-- In the graded category `Mat(C)` a matrix has degree `d` exactly when all its entries have
degree `d` in `C`. -/
theorem matGraded_mem_homDeg_iff (G : GradedShiftCategory C) {M N : Mat_ C} (f : M ⟶ N) (d : ℤ) :
    f ∈ (matGraded G).homDeg M N d ↔ f ∈ Mat_.homDeg G.homDeg M N d :=
  Iff.rfl

/-- In the graded category `Mat(C)` the grading shift acts summand by summand:
`(⊕ Oᵢ){m} = ⊕ Oᵢ{m}`. -/
theorem matGraded_shift (G : GradedShiftCategory C) (m : ℤ) (M : Mat_ C) :
    (matGraded G).shift m M = ⟨M.ι, fun i => G.shift m (M.X i)⟩ :=
  rfl

/-- In the graded category `Mat(C)` a matrix is read between shifted objects entry by entry. -/
theorem matGraded_shiftHom_apply (G : GradedShiftCategory C) (a b : ℤ) {M N : Mat_ C} (f : M ⟶ N)
    (i : M.ι) (j : N.ι) :
    (show (⟨M.ι, fun i => G.shift a (M.X i)⟩ : Mat_ C) ⟶ ⟨N.ι, fun j => G.shift b (N.X j)⟩ from
      (matGraded G).shiftHom a b M N f) i j = G.shiftHom a b (M.X i) (N.X j) (f i j) :=
  rfl

/-- In `Mat(C)` the degrees transform entrywise by the rule of `C`: a matrix of degree `d` read
between `M{a}` and `N{b}` has degree `d + b - a`. -/
theorem matGraded_shiftHom_mem (G : GradedShiftCategory C) (a b : ℤ) {M N : Mat_ C} (f : M ⟶ N)
    (d : ℤ) (hf : f ∈ Mat_.homDeg G.homDeg M N d) :
    (matGraded G).shiftHom a b M N f ∈
      Mat_.homDeg G.homDeg ((matGraded G).shift a M) ((matGraded G).shift b N) (d + b - a) :=
  ((matGraded G).shiftHom_mem_iff a b f d).2 hf

end BarNatanGradingSanity

namespace BarNatanGradingSanity

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- An independent family of subgroups with supremum `⊤` is an internal direct sum. -/
theorem isInternal_of_iSupIndep_of_iSup_eq_top {ι M : Type*} [DecidableEq ι] [AddCommGroup M]
    {A : ι → AddSubgroup M} (h : iSupIndep A) (h' : ⨆ i, A i = ⊤) : DirectSum.IsInternal A :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top
    fun i => AddSubgroup.toIntSubmodule (A i)).2
    ⟨(iSupIndep_map_orderIso_iff AddSubgroup.toIntSubmodule).2 h, by
      rw [← OrderIso.map_iSup, h', OrderIso.map_top]⟩

/-- `Hom(M, N)` in `Mat(C)` is a graded Abelian group in Mathlib's sense: the internal direct sum
of the subgroups of matrices with all entries of degree `d`.
Catalogue: qt-def-grading-on-mat-c-and-on-complexes-kom-c-kom-mat-c. -/
theorem mat_isInternal_homDeg (G : HomGrading C) (M N : Mat_ C) :
    DirectSum.IsInternal (Mat_.homDeg G.homDeg M N) :=
  isInternal_of_iSupIndep_of_iSup_eq_top (mat_iSupIndep_homDeg G M N) (mat_iSup_homDeg G M N)

/-- `K` with every summand of `K^r` shifted by `s r`, the differentials the same matrices: the
shape of the complex `Kh(T)` of Definition 6.4, where `s r = r + n₊ - n₋`. -/
def formalShift (K : CochainComplex (Mat_ C) ℤ) (s : ℤ → ℤ) :
    CochainComplex (Mat_ (FormalShift C)) ℤ where
  X r := { ι := (K.X r).ι, X := fun i => ⟨(K.X r).X i, s r⟩ }
  d r r' := K.d r r'
  shape r r' h := K.shape r r' h
  d_comp_d' r r' r'' _ _ := K.d_comp_d r r' r''

/-- Definition 6.4 through the grading of `Mat(C)`: if a differential of `K` is a matrix of degree
`d`, the same matrix between the chain objects shifted by `s r` and `s r'` has degree
`d + s r' - s r` in the upgrade. With `s r = r + n₊ - n₋` and saddles of degree `-1` the
differentials of `Kh(T)` have degree `0`.
Catalogue: qt-def-grading-on-mat-c-and-on-complexes-kom-c-kom-mat-c. -/
theorem formalShift_d_mem_homDeg (G : HomGrading C) (K : CochainComplex (Mat_ C) ℤ) (s : ℤ → ℤ)
    (r r' d : ℤ) (h : K.d r r' ∈ Mat_.homDeg G.homDeg (K.X r) (K.X r') d) :
    (formalShift K s).d r r' ∈ Mat_.homDeg G.upgrade.homDeg ((formalShift K s).X r)
      ((formalShift K s).X r') (d + s r' - s r) := fun i j => by
  have hd : d + s r' - s r - HomGrading.shiftedDegree 0 (s r) (s r') = d := by
    simp only [HomGrading.shiftedDegree]; ring
  exact (congrArg (K.d r r' i j ∈ G.homDeg _ _ ·) hd).mpr (h i j)

/-- The homogeneous component of degree `d` of a morphism of a category with graded Hom groups,
as an additive map. -/
def homProj (G : HomGrading C) (X Y : C) (d : ℤ) : (X ⟶ Y) →+ (X ⟶ Y) :=
  letI := (isInternal_of_iSupIndep_of_iSup_eq_top (G.iSupIndep_homDeg X Y)
    (G.iSup_homDeg X Y)).chooseDecomposition
  { toFun := fun f => (DirectSum.decompose (G.homDeg X Y) f d : X ⟶ Y)
    map_zero' := by rw [DirectSum.decompose_zero]; rfl
    map_add' := fun f g => by rw [DirectSum.decompose_add]; rfl }

/-- The homogeneous component of degree `d` of a morphism has degree `d`. -/
theorem homProj_mem (G : HomGrading C) {X Y : C} (d : ℤ) (f : X ⟶ Y) :
    homProj G X Y d f ∈ G.homDeg X Y d :=
  let _ := (isInternal_of_iSupIndep_of_iSup_eq_top (G.iSupIndep_homDeg X Y)
    (G.iSup_homDeg X Y)).chooseDecomposition
  (DirectSum.decompose (G.homDeg X Y) f d).2

/-- A morphism of degree `e` is its own component of degree `e`, and its other components are
zero. -/
theorem homProj_of_mem (G : HomGrading C) {X Y : C} {e : ℤ} {f : X ⟶ Y}
    (hf : f ∈ G.homDeg X Y e) (d : ℤ) : homProj G X Y d f = if d = e then f else 0 := by
  let _ := (isInternal_of_iSupIndep_of_iSup_eq_top (G.iSupIndep_homDeg X Y)
    (G.iSup_homDeg X Y)).chooseDecomposition
  split_ifs with h
  · subst h; exact DirectSum.decompose_of_mem_same _ hf
  · exact DirectSum.decompose_of_mem_ne _ hf (Ne.symm h)

/-- Every morphism is the sum of its homogeneous components over any finite set of degrees that
contains the degrees of its nonzero components. -/
theorem sum_homProj (G : HomGrading C) {X Y : C} (f : X ⟶ Y) (s : Finset ℤ)
    (hs : ∀ d, homProj G X Y d f ≠ 0 → d ∈ s) : ∑ d ∈ s, homProj G X Y d f = f := by
  classical
  let _ := (isInternal_of_iSupIndep_of_iSup_eq_top (G.iSupIndep_homDeg X Y)
    (G.iSup_homDeg X Y)).chooseDecomposition
  refine (Finset.sum_subset (fun d hd => hs d fun h0 => ?_) fun d _ hd => ?_).symm.trans
    (DirectSum.sum_support_decompose (G.homDeg X Y) f)
  · rw [DFinsupp.mem_support_toFun] at hd
    exact hd (Subtype.ext h0)
  · rw [DFinsupp.notMem_support_iff] at hd
    exact congrArg Subtype.val hd

/-- The degrees of the nonzero homogeneous components of a morphism are finitely many. -/
theorem exists_finset_homProj (G : HomGrading C) {X Y : C} (f : X ⟶ Y) :
    ∃ s : Finset ℤ, ∀ d, homProj G X Y d f ≠ 0 → d ∈ s := by
  classical
  let _ := (isInternal_of_iSupIndep_of_iSup_eq_top (G.iSupIndep_homDeg X Y)
    (G.iSup_homDeg X Y)).chooseDecomposition
  refine ⟨(DirectSum.decompose (G.homDeg X Y) f).support, fun d hd => ?_⟩
  rw [DFinsupp.mem_support_toFun]
  exact fun h0 => hd (congrArg Subtype.val h0)

/-- Composing with a morphism of degree `0` on the left commutes with taking homogeneous
components. -/
theorem homProj_comp_of_mem_zero (G : HomGrading C) {W X Y : C} {g : W ⟶ X}
    (hg : g ∈ G.homDeg W X 0) (f : X ⟶ Y) (d : ℤ) :
    homProj G W Y d (g ≫ f) = g ≫ homProj G X Y d f := by
  have hf : f ∈ ⨆ e, G.homDeg X Y e := by rw [G.iSup_homDeg]; trivial
  refine AddSubgroup.iSup_induction (G.homDeg X Y)
    (C := fun f => homProj G W Y d (g ≫ f) = g ≫ homProj G X Y d f) hf (fun e f hf => ?_) ?_
    fun f f' hf hf' => ?_
  · rw [homProj_of_mem G hf, homProj_of_mem G (e := e) (by simpa using G.comp_mem hg hf)]
    split_ifs
    · rfl
    · rw [Limits.comp_zero]
  · rw [Limits.comp_zero, map_zero, map_zero, Limits.comp_zero]
  · rw [Preadditive.comp_add, map_add, map_add, hf, hf', Preadditive.comp_add]

/-- Composing with a morphism of degree `0` on the right commutes with taking homogeneous
components. -/
theorem homProj_comp_of_mem_zero' (G : HomGrading C) {W X Y : C} (f : W ⟶ X) {g : X ⟶ Y}
    (hg : g ∈ G.homDeg X Y 0) (d : ℤ) :
    homProj G W Y d (f ≫ g) = homProj G W X d f ≫ g := by
  have hf : f ∈ ⨆ e, G.homDeg W X e := by rw [G.iSup_homDeg]; trivial
  refine AddSubgroup.iSup_induction (G.homDeg W X)
    (C := fun f => homProj G W Y d (f ≫ g) = homProj G W X d f ≫ g) hf (fun e f hf => ?_) ?_
    fun f f' hf hf' => ?_
  · rw [homProj_of_mem G hf, homProj_of_mem G (e := e) (by simpa using G.comp_mem hf hg)]
    split_ifs
    · rfl
    · rw [Limits.zero_comp]
  · rw [Limits.zero_comp, map_zero, map_zero, Limits.zero_comp]
  · rw [Preadditive.add_comp, map_add, map_add, hf, hf', Preadditive.add_comp]

/-- The subgroups of `Kom(C)` are independent in `Hom(K, L)`, for complexes of any length, when
the degree-`d` subgroups of `C` are: a chain map of degree `d` that is a sum of chain maps of
other degrees is zero.
Catalogue: qt-def-grading-on-mat-c-and-on-complexes-kom-c-kom-mat-c. -/
theorem kom_iSupIndep_homDeg (A : ∀ X Y : C, ℤ → AddSubgroup (X ⟶ Y))
    (hA : ∀ X Y, iSupIndep (A X Y)) (K L : CochainComplex C ℤ) :
    iSupIndep (CochainComplex.homDeg A K L) := by
  intro d
  rw [AddSubgroup.disjoint_def]
  intro φ hφ hφ'
  ext r
  have hle : AddSubgroup.map (HomologicalComplex.Hom.fAddMonoidHom r)
      (⨆ e, ⨆ (_ : e ≠ d), CochainComplex.homDeg A K L e) ≤
      ⨆ e, ⨆ (_ : e ≠ d), A (K.X r) (L.X r) e := by
    simp_rw [AddSubgroup.map_iSup]
    refine iSup₂_mono fun e _ => ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    exact hψ r
  exact (AddSubgroup.disjoint_def.1 (hA _ _ d)) (hφ r) (hle ⟨φ, hφ', rfl⟩)

/-- The homogeneous component of degree `d` of a chain map between complexes whose differentials
have degree `0`: componentwise the homogeneous components. -/
def komProj (G : HomGrading C) {K L : CochainComplex C ℤ}
    (hK : ∀ r r', K.d r r' ∈ G.homDeg (K.X r) (K.X r') 0)
    (hL : ∀ r r', L.d r r' ∈ G.homDeg (L.X r) (L.X r') 0) (d : ℤ) (φ : K ⟶ L) : K ⟶ L where
  f r := homProj G (K.X r) (L.X r) d (φ.f r)
  comm' r r' _ := by
    rw [← homProj_comp_of_mem_zero' G _ (hL r r'), ← homProj_comp_of_mem_zero G (hK r r'),
      φ.comm]

/-- The subgroups of `Kom(C)` span `Hom(K, L)` when `K` has finite length and the differentials
of `K` and `L` have degree `0`: each chain map is the sum of its homogeneous components, which
are chain maps.
Catalogue: qt-def-grading-on-mat-c-and-on-complexes-kom-c-kom-mat-c. -/
theorem kom_iSup_homDeg (G : HomGrading C) {K L : CochainComplex C ℤ}
    (hK : ∀ r r', K.d r r' ∈ G.homDeg (K.X r) (K.X r') 0)
    (hL : ∀ r r', L.d r r' ∈ G.homDeg (L.X r) (L.X r') 0)
    (hb : ∃ a b : ℤ, K.IsStrictlyGE a ∧ K.IsStrictlyLE b) :
    ⨆ d, CochainComplex.homDeg G.homDeg K L d = ⊤ := by
  classical
  obtain ⟨a, b, _, _⟩ := hb
  refine eq_top_iff.2 fun φ _ => ?_
  choose s hs using fun r => exists_finset_homProj G (φ.f r)
  have h0 : ∀ r, r ∉ Finset.Icc a b → φ.f r = 0 := fun r hr => by
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hr
    rcases hr with hr | hr
    · exact (K.isZero_of_isStrictlyGE a r hr).eq_of_src _ _
    · exact (K.isZero_of_isStrictlyLE b r hr).eq_of_src _ _
  have hφ : φ = ∑ d ∈ (Finset.Icc a b).biUnion s, komProj G hK hL d φ := by
    ext r
    rw [← HomologicalComplex.Hom.fAddMonoidHom_apply r
      (∑ d ∈ (Finset.Icc a b).biUnion s, komProj G hK hL d φ), map_sum]
    refine (sum_homProj G (φ.f r) _ fun d hd => ?_).symm
    by_cases hr : r ∈ Finset.Icc a b
    · exact Finset.mem_biUnion.2 ⟨r, hr, hs r d hd⟩
    · exact absurd (by rw [h0 r hr, map_zero]) hd
  rw [hφ]
  exact sum_mem fun d _ => (le_iSup (CochainComplex.homDeg G.homDeg K L) d)
    fun r => homProj_mem G d (φ.f r)

/-- `Kom(C)` for complexes of finite length with differentials of degree `0`: `Hom(K, L)` is the
internal direct sum of the chain maps all of whose components have degree `d`.
Catalogue: qt-def-grading-on-mat-c-and-on-complexes-kom-c-kom-mat-c. -/
theorem kom_isInternal_homDeg (G : HomGrading C) {K L : CochainComplex C ℤ}
    (hK : ∀ r r', K.d r r' ∈ G.homDeg (K.X r) (K.X r') 0)
    (hL : ∀ r r', L.d r r' ∈ G.homDeg (L.X r) (L.X r') 0)
    (hb : ∃ a b : ℤ, K.IsStrictlyGE a ∧ K.IsStrictlyLE b) :
    DirectSum.IsInternal (CochainComplex.homDeg G.homDeg K L) :=
  isInternal_of_iSupIndep_of_iSup_eq_top (kom_iSupIndep_homDeg G.homDeg G.iSupIndep_homDeg K L)
    (kom_iSup_homDeg G hK hL hb)

/-- `Kom(Mat(C))`, graded as in (i): for complexes of finite length over `Mat(C)` whose
differentials are matrices of degree `0`, `Hom(K, L)` is the internal direct sum of the chain maps
all of whose components are matrices with all entries of degree `d`.
Catalogue: qt-def-grading-on-mat-c-and-on-complexes-kom-c-kom-mat-c. -/
theorem kom_mat_isInternal_homDeg (G : HomGrading C) {K L : CochainComplex (Mat_ C) ℤ}
    (hK : ∀ r r', K.d r r' ∈ Mat_.homDeg G.homDeg (K.X r) (K.X r') 0)
    (hL : ∀ r r', L.d r r' ∈ Mat_.homDeg G.homDeg (L.X r) (L.X r') 0)
    (hb : ∃ a b : ℤ, K.IsStrictlyGE a ∧ K.IsStrictlyLE b) :
    DirectSum.IsInternal (CochainComplex.homDeg (Mat_.homDeg G.homDeg) K L) := by
  obtain ⟨H, hH⟩ := mat_exists_homGrading G
  have h : H.homDeg = Mat_.homDeg G.homDeg :=
    funext fun M => funext fun N => funext fun d => hH M N d
  rw [← h] at hK hL ⊢
  exact kom_isInternal_homDeg H hK hL hb

/-- The chainwise shift of a complex over a graded category: `(Ωʳ, dʳ){m} = (Ωʳ{m}, dʳ)`, the
differentials read in the Hom groups of the shifted objects. -/
def komShift (G : GradedShiftCategory C) (m : ℤ) (K : CochainComplex C ℤ) :
    CochainComplex C ℤ where
  X r := G.shift m (K.X r)
  d r r' := G.shiftHom m m _ _ (K.d r r')
  shape r r' h := by rw [K.shape r r' h, map_zero]
  d_comp_d' r r' r'' _ _ := by rw [← G.shiftHom_comp, K.d_comp_d, map_zero]

/-- Chain maps `K → L` are the chain maps `K{a} → L{b}`, componentwise by the identification of
the Hom groups of `C`. -/
def komShiftHom (G : GradedShiftCategory C) (a b : ℤ) (K L : CochainComplex C ℤ) :
    (K ⟶ L) ≃+ (komShift G a K ⟶ komShift G b L) where
  toFun φ :=
    { f := fun r => G.shiftHom a b _ _ (φ.f r)
      comm' := fun r r' _ => by
        change G.shiftHom a b _ _ (φ.f r) ≫ G.shiftHom b b _ _ (L.d r r') =
          G.shiftHom a a _ _ (K.d r r') ≫ G.shiftHom a b _ _ (φ.f r')
        rw [← G.shiftHom_comp, ← G.shiftHom_comp, φ.comm] }
  invFun ψ :=
    { f := fun r => (G.shiftHom a b _ _).symm (ψ.f r)
      comm' := fun r r' _ => by
        apply (G.shiftHom a b _ _).injective
        have h : ∀ r, G.shiftHom a b (K.X r) (L.X r)
            ((G.shiftHom a b (K.X r) (L.X r)).symm (ψ.f r)) = ψ.f r :=
          fun r => AddEquiv.apply_symm_apply _ _
        rw [G.shiftHom_comp a b b, G.shiftHom_comp a a b, h, h]
        exact ψ.comm r r' }
  left_inv φ := by ext r; exact (G.shiftHom a b _ _).symm_apply_apply _
  right_inv ψ := by ext r; exact (G.shiftHom a b _ _).apply_symm_apply _
  map_add' φ ψ := by ext r; exact map_add (G.shiftHom a b _ _) _ _

/-- Shifting a complex by `0` does nothing. -/
theorem komShift_zero (G : GradedShiftCategory C) (K : CochainComplex C ℤ) :
    komShift G 0 K = K := by
  refine HomologicalComplex.ext (funext fun r => G.shift_zero (K.X r)) fun r r' _ => ?_
  change G.shiftHom 0 0 _ _ (K.d r r') ≫ eqToHom _ = eqToHom _ ≫ K.d r r'
  rw [G.shiftHom_zero, Category.assoc, Category.assoc]
  exact congrArg (eqToHom _ ≫ ·)
    ((congrArg (K.d r r' ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _))

/-- Shifting a complex by `b` and then by `a` is shifting it by `a + b`. -/
theorem komShift_add (G : GradedShiftCategory C) (a b : ℤ) (K : CochainComplex C ℤ) :
    komShift G (a + b) K = komShift G a (komShift G b K) := by
  refine HomologicalComplex.ext (funext fun r => G.shift_add a b (K.X r)) fun r r' _ => ?_
  change G.shiftHom (a + b) (a + b) _ _ (K.d r r') ≫ eqToHom _ =
    eqToHom _ ≫ G.shiftHom a a _ _ (G.shiftHom b b _ _ (K.d r r'))
  rw [G.shiftHom_add, Category.assoc, Category.assoc]
  exact congrArg (eqToHom _ ≫ ·)
    ((congrArg (G.shiftHom a a _ _ (G.shiftHom b b _ _ (K.d r r')) ≫ ·)
      (eqToHom_trans _ _)).trans (Category.comp_id _))

/-- The chainwise shift: over a graded category there are a shift `K ↦ K{m}` of complexes with
chain objects `Ωʳ{m}` and the same differentials (read in `Mor(Ωʳ{m}, Ωʳ⁺¹{m}) = Mor(Ωʳ, Ωʳ⁺¹)`),
and identifications `Hom(K, L) = Hom(K{a}, L{b})` componentwise those of `C`, such that
`K{0} = K`, `K{a + b} = K{b}{a}`, and a chain map of degree `d` in `Hom(K, L)` has degree
`d + b - a` in `Hom(K{a}, L{b})`.
Catalogue: qt-def-grading-on-mat-c-and-on-complexes-kom-c-kom-mat-c. -/
theorem kom_exists_shift (G : GradedShiftCategory C) :
    ∃ (S : ℤ → CochainComplex C ℤ → CochainComplex C ℤ)
      (e : ∀ (a b : ℤ) (K L : CochainComplex C ℤ), (K ⟶ L) ≃+ (S a K ⟶ S b L))
      (hX : ∀ (m : ℤ) (K : CochainComplex C ℤ) (r : ℤ), (S m K).X r = G.shift m (K.X r)),
      (∀ (m : ℤ) (K : CochainComplex C ℤ) (r r' : ℤ), (S m K).d r r' =
        eqToHom (hX m K r) ≫ G.shiftHom m m _ _ (K.d r r') ≫ eqToHom (hX m K r').symm) ∧
      (∀ (a b : ℤ) (K L : CochainComplex C ℤ) (φ : K ⟶ L) (r : ℤ), (e a b K L φ).f r =
        eqToHom (hX a K r) ≫ G.shiftHom a b _ _ (φ.f r) ≫ eqToHom (hX b L r).symm) ∧
      (∀ K, S 0 K = K) ∧ (∀ a b K, S (a + b) K = S a (S b K)) ∧
      ∀ (a b : ℤ) (K L : CochainComplex C ℤ) (φ : K ⟶ L) (d : ℤ),
        e a b K L φ ∈ CochainComplex.homDeg G.homDeg (S a K) (S b L) (d + b - a) ↔
          φ ∈ CochainComplex.homDeg G.homDeg K L d :=
  ⟨komShift G, komShiftHom G, fun _ _ _ => rfl,
    fun _ _ _ _ => ((Category.id_comp _).trans (Category.comp_id _)).symm,
    fun _ _ _ _ _ _ => ((Category.id_comp _).trans (Category.comp_id _)).symm,
    komShift_zero G, komShift_add G,
    fun a b _ _ φ d => forall_congr' fun r => G.shiftHom_mem_iff a b (φ.f r) d⟩

end BarNatanGradingSanity

namespace BarNatanGradingSanity

open Polynomial

/-- Finite length is needed for the subgroups of `Kom(C)` to span: on the complex over `ℤ[x]`
with `⋆` in every degree and zero differentials, the chain map with component `xʳ` in each degree
`r ≥ 0` is not a finite sum of chain maps with all components of one degree.
Catalogue: qt-def-grading-on-mat-c-and-on-complexes-kom-c-kom-mat-c. -/
theorem kom_polyComplex_iSup_homDeg_ne_top :
    ⨆ d, CochainComplex.homDeg polyHomGrading.homDeg polyComplex polyComplex d ≠ ⊤ := by
  intro h
  have key : ∀ ψ ∈ ⨆ d, CochainComplex.homDeg polyHomGrading.homDeg polyComplex polyComplex d,
      ∃ N : ℕ, ∀ r, (show ℤ[X] from ψ.f r).natDegree ≤ N := by
    intro ψ hψ
    refine AddSubgroup.iSup_induction _
      (C := fun ψ : polyComplex ⟶ polyComplex => ∃ N : ℕ, ∀ r, (show ℤ[X] from ψ.f r).natDegree ≤ N)
      hψ (fun d ψ hψ => ⟨d.toNat, fun r => ?_⟩) ⟨0, fun r => ?_⟩ ?_
    · refine natDegree_le_iff_coeff_eq_zero.2 fun n hn => hψ r n ?_
      simp only [Set.mem_ofPred_eq]
      omega
    · exact (natDegree_zero (R := ℤ)).le
    · rintro ψ ψ' ⟨N, hN⟩ ⟨N', hN'⟩
      exact ⟨max N N', fun r => (natDegree_add_le _ _).trans (max_le_max (hN r) (hN' r))⟩
  obtain ⟨N, hN⟩ := key (polyChainMap fun r => X ^ r.toNat) (by rw [h]; trivial)
  have h1 := hN (N + 1 : ℕ)
  have h2 : (show ℤ[X] from (polyChainMap fun r => X ^ r.toNat).f (N + 1 : ℕ)) = X ^ (N + 1) := by
    show (X : ℤ[X]) ^ ((N + 1 : ℕ) : ℤ).toNat = X ^ (N + 1)
    rw [Int.toNat_natCast]
  rw [h2, natDegree_X_pow] at h1
  omega

end BarNatanGradingSanity
