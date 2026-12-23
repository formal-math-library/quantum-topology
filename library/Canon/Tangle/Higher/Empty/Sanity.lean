import Canon.Tangle.Higher.Empty
import Canon.Lemmas.Tangle.Higher.PointBoundary
import Canon.Lemmas.Tangle.Higher.EmptyLevel
import Canon.Lemmas.Tangle.Higher.EmptyFibre
import Canon.Lemmas.Tangle.Higher.EmptySection
import Canon.Lemmas.Tangle.Higher.Juxtapose

/-!
# Tests for the inclusion of the empty tangles

The tests check `HigherTangle.Tang.empty`, the base point of the space of framed tangles, against
Ayala and Francis.  A family of intervals goes to the tangle with these intervals and the empty
manifold; the map is injective at every level and its image consists of exactly the tangles with
the empty manifold, so that the empty tangles form a copy of the space of intervals, all of whose
levels are weakly contractible.  It is a section of the projection that sends a tangle to its
intervals, and the only one whose tangles are empty.  At a level with a single interval in one
of the delooping directions every tangle is empty, the map is an isomorphism and the level of
the space of framed tangles is weakly contractible; the framed point is not in its image.
Among the tangles of dimension zero, the configurations of points, the empty tangles are
isolated: a simplex with one empty fibre, or with one empty vertex or face, is an empty tangle,
and no edge joins the framed point to an empty tangle.  The base point is fixed by every
translation of `ℝ^r` and is the unit for placing tangles side by side.  When there is a delooping direction the
base point is forced: no other map puts a tangle over every family of intervals.  The boundary of
the framed point goes through the base point, so that the origin is an endomorphism of it.
-/

namespace HigherTangle

namespace Tang

namespace EmptySanity

open CategoryTheory Opposite Simplicial CartesianMonoidalCategory HigherBord

variable {r e n : ℕ}

/-- The inclusion of the empty tangles is injective at every level and in every simplicial
degree. -/
theorem empty_app_injective (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ) :
    Function.Injective (((Tang.empty r e n).app K).app L) := fun _ _ h =>
  congrArg (fun σ => σ.I) h

/-- The image of the inclusion consists of exactly the tangles with the empty manifold. -/
theorem mem_range_empty_app_iff (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (σ : ((Tang r e n).obj K).obj L) :
    σ ∈ Set.range (((Tang.empty r e n).app K).app L) ↔ σ.M = ∅ := by
  constructor
  · rintro ⟨I, rfl⟩
    rfl
  · intro h
    exact ⟨σ.I, (TangSimplex.eq_empty_of_M_eq_empty σ h).symm⟩

/-- At a level with a single interval in one of the first `e` directions all tangles are empty:
the inclusion of the empty tangles is onto. -/
theorem empty_app_surjective (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (i : Fin (e + n))
    (hi : (i : ℕ) < e) (hK : (K.unop i).len = 0) (L : SimplexCategoryᵒᵖ) :
    Function.Surjective (((Tang.empty r e n).app K).app L) := fun σ =>
  (mem_range_empty_app_iff K L σ).2 (TangSimplex.M_eq_empty σ i hi hK)

/-- The empty tangles are a section of the projection to the intervals: sending a tangle to its
intervals is a map of multi-simplicial spaces from the framed tangles to the families of
intervals, and the inclusion of the empty tangles followed by this map is the identity. -/
theorem exists_empty_comp_eq_id (r e n : ℕ) :
    ∃ p : Tang r e n ⟶ IntN (e + n),
      (∀ (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
        (σ : ((Tang r e n).obj K).obj L), (p.app K).app L σ = σ.I) ∧
      Tang.empty r e n ≫ p = 𝟙 (IntN (e + n)) :=
  ⟨{ app := fun _ =>
        { app := fun _ => TypeCat.ofHom fun σ => σ.I
          naturality := fun _ _ _ => rfl }
     naturality := fun _ _ _ => rfl }, fun _ _ _ => rfl, rfl⟩

/-- The inclusion of the empty tangles is the only map from the space of families of intervals
to the space of framed tangles that sends every family of intervals to a tangle with these
intervals and the empty manifold. -/
theorem eq_empty_of_I_eq_of_M_eq_empty (s : IntN (e + n) ⟶ Tang r e n)
    (hI : ∀ (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
      (I : ((IntN (e + n)).obj K).obj L), ((s.app K).app L I).I = I)
    (hM : ∀ (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
      (I : ((IntN (e + n)).obj K).obj L), ((s.app K).app L I).M = ∅) :
    s = Tang.empty r e n := by
  ext K L : 5
  funext I
  exact (TangSimplex.eq_empty_of_M_eq_empty _ (hM K L I)).trans
    (congrArg (TangSimplex.empty r) (hI K L I))

/-- The framed point is not an empty tangle. -/
theorem point_notMem_range_empty_app (r e n : ℕ) :
    Tang.point r e n ∉ Set.range (((Tang.empty r e n).app _).app _) := by
  rw [mem_range_empty_app_iff]
  exact (Tang.point_M_nonempty r e n).ne_empty

/-- At every level the empty tangles form a weakly contractible simplicial subset of the space of
framed tangles, its base point: the inclusion of the empty tangles is a monomorphism of
simplicial sets, and its source, the space of families of intervals, is weakly contractible. -/
theorem mono_empty_app (r e n : ℕ) (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) :
    Mono ((Tang.empty r e n).app K) ∧
      HigherCat.IsWeakEquivalence (toUnit ((IntN (e + n)).obj K)) :=
  ⟨Tang.mono_empty_app r e n K, IntN.isWeakEquivalence_toUnit (e + n) K⟩

/-- At a level with a single interval in one of the delooping directions the inclusion of the
empty tangles is an isomorphism of simplicial sets, and the space of framed tangles of this
level is weakly contractible: the empty tangle is its only tangle, up to the contractible choice
of the intervals. -/
theorem isIso_empty_app (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (i : Fin (e + n))
    (hi : (i : ℕ) < e) (hK : (K.unop i).len = 0) :
    IsIso ((Tang.empty r e n).app K) ∧
      HigherCat.IsWeakEquivalence (toUnit ((Tang r e n).obj K)) :=
  ⟨Tang.isIso_empty_app K i hi hK, Tang.isWeakEquivalence_toUnit_of_len_eq_zero K i hi hK⟩

/-- Points do not appear or disappear along a family of configurations: a simplex of framed
tangles of dimension zero whose fibre over one parameter is empty is an empty tangle. -/
theorem mem_range_empty_app_of_fibre_eq_empty (K : (Fin (e + 0) → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ) (σ : ((Tang r e 0).obj K).obj L) (s : ExtSimplex L.unop.len)
    (hs : fibre σ.M s = ∅) : σ ∈ Set.range (((Tang.empty r e 0).app K).app L) :=
  (mem_range_empty_app_iff K L σ).2 (TangSimplex.M_eq_empty_of_fibre_eq_empty σ s hs)

/-- At every level of the space of framed tangles of dimension zero the empty tangles are a union
of connected components: a simplex one of whose simplicial restrictions, a vertex or a face say,
is an empty tangle is an empty tangle.  In Remark 3.13 the space of `k`-morphisms is the disjoint
union `∐_{r ≥ 0} Conf_r(ℝ^k)` of configuration spaces, and the empty configuration is its
summand `r = 0`. -/
theorem mem_range_empty_app_of_map_mem_range (K : (Fin (e + 0) → SimplexCategory)ᵒᵖ)
    {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (σ : ((Tang r e 0).obj K).obj L)
    (h : ((Tang r e 0).obj K).map φ σ ∈ Set.range (((Tang.empty r e 0).app K).app L')) :
    σ ∈ Set.range (((Tang.empty r e 0).app K).app L) :=
  (mem_range_empty_app_iff K L σ).2 (TangSimplex.M_eq_empty_of_spatial_M_eq_empty _ σ
    ((mem_range_empty_app_iff K L' _).1 h))

/-- When there is a delooping direction the base point is forced: the inclusion of the empty
tangles is the only map that puts over every family of intervals some tangle with these
intervals, whatever the manifold and the framing of this tangle. -/
theorem eq_empty_of_I_eq (he : 0 < e) (s : IntN (e + n) ⟶ Tang r e n)
    (hI : ∀ (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
      (I : ((IntN (e + n)).obj K).obj L), ((s.app K).app L I).I = I) :
    s = Tang.empty r e n := by
  refine Tang.eq_empty_of_comp_intervals he s ?_
  ext K L : 5
  funext I
  exact hI K L I

/-- Remark 3.13 below the codimension: at a level with a single interval in a delooping direction
there is exactly one tangle over each family of intervals, the image of this family. -/
theorem existsUnique_tangle_of_len_eq_zero (K : (Fin (e + n) → SimplexCategory)ᵒᵖ)
    (i : Fin (e + n)) (hi : (i : ℕ) < e) (hK : (K.unop i).len = 0) (L : SimplexCategoryᵒᵖ)
    (I : ((IntN (e + n)).obj K).obj L) :
    (∃! σ : ((Tang r e n).obj K).obj L, σ.I = I) ∧
      (((Tang.empty r e n).app K).app L I).I = I := by
  refine ⟨⟨((Tang.empty r e n).app K).app L I, rfl, fun σ hσ => ?_⟩, rfl⟩
  exact (TangSimplex.eq_empty_of_M_eq_empty σ (TangSimplex.M_eq_empty σ i hi hK)).trans
    (congrArg (TangSimplex.empty r) hσ)

/-- The origin is an endomorphism of the base point: the classifying map of the framed point
restricts on the boundary of the `e`-cell to the classifying map of its intervals followed by
the inclusion of the empty tangles. -/
theorem point_boundary_through_empty (r e n : ℕ) :
    HigherCat.representableBoundaryι (HigherCat.cellIndex (e + n) e) ≫
        HigherCat.representable.desc (Tang.point r e n) =
      (HigherCat.representableBoundaryι (HigherCat.cellIndex (e + n) e) ≫
          HigherCat.representable.desc (Tang.pointIntervals e n)) ≫
        Tang.empty r e n :=
  Tang.cellBoundary_point r e n

/-- In dimension zero no edge of the space of tangles joins the framed point, the configuration
of one point, to an empty tangle. -/
theorem not_edge_from_empty_to_point (r e : ℕ) :
    ¬ ∃ (σ : ((Tang r e 0).obj (op (HigherCat.cellIndex (e + 0) e))) _⦋1⦌)
        (φ ψ : op ⦋1⦌ ⟶ op ⦋0⦌),
      ((Tang r e 0).obj _).map φ σ ∈ Set.range (((Tang.empty r e 0).app _).app (op ⦋0⦌)) ∧
        ((Tang r e 0).obj _).map ψ σ = Tang.point r e 0 := by
  rintro ⟨σ, φ, ψ, hφ, hψ⟩
  obtain ⟨I, rfl⟩ := mem_range_empty_app_of_map_mem_range _ φ σ hφ
  exact point_notMem_range_empty_app r e 0 ⟨_, ((Tang.empty r e 0).app _).naturality_apply ψ I
    |>.trans hψ⟩

/-- The base point is fixed by all translations of `ℝ^r`: the translate of the image of a family
of intervals is that image. -/
theorem translate_empty_app (a : Fin r → ℝ) (K : (Fin (e + n) → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ) (I : ((IntN (e + n)).obj K).obj L) :
    TangSimplex.translate a (((Tang.empty r e n).app K).app L I) =
      ((Tang.empty r e n).app K).app L I :=
  TangSimplex.eq_empty_of_M_eq_empty _ (Set.eq_empty_iff_forall_notMem.2 fun _ h => h)

/-- The base point is the unit for placing tangles side by side: the manifold of the image of
the intervals of a tangle `σ` is disjoint from that of `σ`, and the only tangle that has the
intervals of `σ`, the union of the two manifolds and the framing of `σ` on its part is `σ`. -/
theorem union_empty_app (K : (Fin (e + n) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (σ : ((Tang r e n).obj K).obj L) :
    Disjoint σ.M (((Tang.empty r e n).app K).app L σ.I).M ∧
      ∀ ρ : ((Tang r e n).obj K).obj L, ρ.I = σ.I →
        ρ.M = σ.M ∪ (((Tang.empty r e n).app K).app L σ.I).M →
        (∀ s v (hv : v ∈ fibre σ.M s) (hv' : v ∈ fibre ρ.M s) t,
          (ρ.framing s).toFun ⟨v, hv'⟩ t = (σ.framing s).toFun ⟨v, hv⟩ t) → ρ = σ := by
  refine ⟨Set.disjoint_left.2 fun _ _ h => h, fun ρ hI hM hf => ?_⟩
  have hMσ : ρ.M = σ.M := hM.trans (Set.union_empty σ.M)
  refine TangSimplex.ext_framing (PBordSimplex.ext hI hMσ) fun s v hv hv' t => ?_
  exact hf s v hv' hv t

end EmptySanity

end Tang

end HigherTangle
