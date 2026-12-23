import Canon.Lemmas.ComplementaryLemmas.HigherDirectImage.SevenPoints
import Canon.Topology.Stratified.MuStratification
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for µ-stratifications

* A space with one admissible stratum, and the empty space with none, have a µ-stratification.
* The complex line is stratified by a point and its complement, adapted to the conormals of both.
* The strata partition the space, they are finite in number, and the closure of a stratum is a union
  of strata.
* There is none if a covector lies in no conormal; and a space of seven points with two strata has
  none with these strata, because the first higher direct image of a constant sheaf is not locally
  constant, though the direct images themselves are.
-/

noncomputable section

namespace TopCat.MuStratificationSanity

universe u

open CategoryTheory TopologicalSpace Topology

variable {k : Type u} [Field k] {X : TopCat.{u}} {IsStratum : Set X → Prop} {T : Type u}
  {conormal : Set X → Set T} {N : Set T}

/-- If `X` is nonempty and an admissible stratum and `N` lies in its conormal, then `X` has a
µ-stratification adapted to `N` with one stratum. -/
theorem nonempty_of_subset_conormal_univ [Nonempty X] (hY : IsStratum Set.univ)
    (hN : N ⊆ conormal Set.univ) : Nonempty (MuStratification k X IsStratum conormal N) :=
  ⟨{ ι := PUnit.{u + 1}
     finite := inferInstance
     stratum := fun _ => Set.univ
     nonempty := fun _ => Set.univ_nonempty
     isLocallyClosed := fun _ => isClosed_univ.isLocallyClosed
     isStratum := fun _ => hY
     pairwiseDisjoint := Subsingleton.pairwise
     iUnion_eq := Set.iUnion_const _
     frontier := fun _ _ _ => by rw [closure_univ]
     subset_conormal := hN.trans (Set.subset_iUnion (fun _ : PUnit.{u + 1} => conormal Set.univ) ⟨⟩)
     isLocallyConstant := fun _ _ _ _ hF n =>
       ComplementaryLemmas.isLocallyConstant_pullback_rightDerived_of_isOpen
         isOpen_univ.isOpenEmbedding_subtypeVal n hF }⟩

/-- The empty space has a µ-stratification with no strata, adapted to the empty set. -/
theorem nonempty_of_isEmpty [IsEmpty X] : Nonempty (MuStratification k X IsStratum conormal ∅) :=
  ⟨⟨PEmpty.{u + 1}, inferInstance, PEmpty.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim,
    Subsingleton.pairwise, Set.eq_univ_of_forall fun x => isEmptyElim x, fun i => i.elim,
    Set.empty_subset _, fun i => i.elim⟩⟩

/-- A µ-stratification of the empty space has no strata. -/
theorem isEmpty_ι_of_isEmpty [IsEmpty X] (σ : MuStratification k X IsStratum conormal N) :
    IsEmpty σ.ι :=
  ⟨fun i => isEmptyElim (σ.nonempty i).some⟩

/-- Every point lies in exactly one stratum. -/
theorem existsUnique_mem_stratum (σ : MuStratification k X IsStratum conormal N) (x : X) :
    ∃! i, x ∈ σ.stratum i := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (σ.iUnion_eq ▸ Set.mem_univ x : x ∈ ⋃ i, σ.stratum i)
  refine ⟨i, hi, fun j hj => ?_⟩
  by_contra hne
  exact Set.disjoint_left.1 (σ.pairwiseDisjoint hne) hj hi

/-- The closure of a stratum is the union of the strata that it contains. -/
theorem closure_stratum_eq (σ : MuStratification k X IsStratum conormal N) (i : σ.ι) :
    closure (σ.stratum i) = ⋃ (j) (_ : σ.stratum j ⊆ closure (σ.stratum i)), σ.stratum j := by
  refine subset_antisymm (fun x hx => ?_) (Set.iUnion₂_subset fun j hj => hj)
  obtain ⟨j, hj, -⟩ := existsUnique_mem_stratum σ x
  exact Set.mem_iUnion₂.2 ⟨j, σ.frontier i j ⟨x, hx, hj⟩, hj⟩

/-- If some element of `N` lies in no conormal, then there is no µ-stratification adapted to `N`. -/
theorem isEmpty_of_not_mem_conormal (h : ∃ ξ ∈ N, ∀ s, ξ ∉ conormal s) :
    IsEmpty (MuStratification k X IsStratum conormal N) :=
  ⟨fun σ => by
    obtain ⟨ξ, hξ, hn⟩ := h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (σ.subset_conormal hξ)
    exact hn _ hi⟩

end TopCat.MuStratificationSanity

namespace ComplementaryLemmas.MuStratification

open TopCat

/-- There are finitely many strata: if the admissible ones have at most one point, then the space is
finite. -/
theorem finite_of_subsingleton {k : Type} [Field k] {X : TopCat.{0}} {IsStratum : Set X → Prop}
    {T : Type} {conormal : Set X → Set T} {N : Set T}
    (σ : TopCat.MuStratification k X IsStratum conormal N)
    (h : ∀ s, IsStratum s → s.Subsingleton) : Finite X := by
  have := σ.finite
  choose f hf using fun x => (MuStratificationSanity.existsUnique_mem_stratum σ x).exists
  exact Finite.of_injective f fun x y hxy => h _ (σ.isStratum (f x)) (hf x) (hxy ▸ hf y)

/-! ### The complex line with a point -/

/-- The strata of the complex line: the complex points of the locally closed subvarieties of the
affine line, that is, the finite sets and their complements. -/
def IsStratumLine (s : Set (TopCat.of ℂ)) : Prop := s.Finite ∨ sᶜ.Finite

open Classical in
/-- The closure of the conormal of a stratum of the complex line, in the cotangent bundle `ℂ × ℂ`: the
fibres over a finite set, and the zero section over an infinite one. -/
def conormalLine (s : Set (TopCat.of ℂ)) : Set (ℂ × ℂ) :=
  if s.Finite then {p | p.1 ∈ s} else {p | p.2 = 0}

/-- The complex line with the strata `{0}` and `ℂ ∖ {0}`, adapted to the union of the zero section and
the fibre over `0`. -/
def line (k : Type) [Field k] :
    TopCat.MuStratification k (TopCat.of ℂ) IsStratumLine conormalLine {p | p.1 = 0 ∨ p.2 = 0} where
  ι := Bool
  finite := inferInstance
  stratum b := cond b {0} {0}ᶜ
  nonempty
    | true => Set.singleton_nonempty _
    | false => ⟨(1 : ℂ), one_ne_zero⟩
  isLocallyClosed
    | true => isClosed_singleton.isLocallyClosed
    | false => isOpen_compl_singleton.isLocallyClosed
  isStratum
    | true => Or.inl (Set.finite_singleton _)
    | false => Or.inr (by simp)
  pairwiseDisjoint := by
    rintro (_ | _) (_ | _) h
    · exact (h rfl).elim
    · exact disjoint_compl_left
    · exact disjoint_compl_right
    · exact (h rfl).elim
  iUnion_eq := Set.eq_univ_of_forall fun x => Set.mem_iUnion.2
    ((em (x ∈ ({0} : Set ℂ))).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩)
  frontier := by
    rintro (_ | _) (_ | _) h
    · exact subset_closure
    · exact fun x _ => (dense_compl_singleton (0 : ℂ)).closure_eq ▸ Set.mem_univ x
    · obtain ⟨x, hx, hx'⟩ := h
      exact (hx' (closure_singleton.subset hx)).elim
    · exact subset_closure
  subset_conormal := by
    rintro p (hp | hp)
    · refine Set.mem_iUnion.2 ⟨true, ?_⟩
      rwa [conormalLine, if_pos (show (cond true ({0} : Set ℂ) {0}ᶜ).Finite from
        Set.finite_singleton _)]
    · refine Set.mem_iUnion.2 ⟨false, ?_⟩
      rwa [conormalLine, if_neg (show ¬ (cond false ({0} : Set ℂ) {0}ᶜ).Finite from
        (Set.finite_singleton _).infinite_compl)]
  isLocallyConstant := by
    rintro (_ | _) (_ | _) h F hF n
    · exact isLocallyConstant_pullback_rightDerived_of_isOpen
        isOpen_compl_singleton.isOpenEmbedding_subtypeVal n hF
    · have : Subsingleton (TopCat.of ↥(cond true ({0} : Set ℂ) {0}ᶜ)) :=
        Set.subsingleton_singleton.coe_sort
      exact isLocallyConstant_of_subsingleton _
    · exact (one_ne_zero (closure_singleton.subset (h (one_ne_zero (α := ℂ))))).elim
    · have : Subsingleton (TopCat.of ↥(cond true ({0} : Set ℂ) {0}ᶜ)) :=
        Set.subsingleton_singleton.coe_sort
      exact isLocallyConstant_of_subsingleton _

/-! ### The first higher direct image -/

/-- A space of seven points has no µ-stratification into the cone and the base: the first higher direct
image of a constant sheaf on the cone is not locally constant on the base. -/
theorem not_sevenPoints {k : Type} [Field k] {IsStratum : Set (TopCat.of SevenPoints) → Prop}
    {T : Type} {conormal : Set (TopCat.of SevenPoints) → Set T} {N : Set T}
    (σ : TopCat.MuStratification k (TopCat.of SevenPoints) IsStratum conormal N) {i j : σ.ι}
    (hi : σ.stratum i = SevenPoints.cone) : σ.stratum j ≠ SevenPoints.base := by
  intro hj
  have h := σ.isLocallyConstant i j (hi ▸ hj ▸ SevenPoints.base_subset_closure_cone)
  rw [hi, hj] at h
  obtain ⟨F, hF, hn⟩ := SevenPoints.exists_not_isLocallyConstant k
  exact hn (h F hF 1)

end ComplementaryLemmas.MuStratification

end
