import Canon.Topology.PiecewiseLinear.SimplicialManifold
import Canon.SimplicialComplex.SingularManifold
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary
import Canon.Lemmas.SimplicialComplex.SimplexBoundaryOrientationUnique
import Canon.Lemmas.SimplicialComplex.SimplexBoundaryManifold
import Mathlib.LinearAlgebra.Matrix.Permutation

open Geometry

noncomputable section

namespace SimplicialManifold.Sanity

def ofFacets {ι : Type*} (S : Finset (Finset ι)) : PreAbstractSimplicialComplex ι where
  faces := {t | t.Nonempty ∧ ∃ s ∈ S, t ⊆ s}
  isRelLowerSet_faces := fun _ ⟨hne, s, hs, hts⟩ =>
    ⟨hne, fun _ hu hune => ⟨hune, s, hs, hu.trans hts⟩⟩

abbrev stdSimplex (n : ℕ) : OrderedSimplicialComplex (Fin (n + 1)) where
  toPreAbstractSimplicialComplex := ⊤
  lt v w := v < w
  exists_mem_of_lt {v w} _ := ⟨{v, w}, Finset.insert_nonempty _ _, by simp, by simp⟩
  irrefl := lt_irrefl
  trans := by intros; apply lt_trans <;> assumption
  total _ _ _ _ _ _ h := lt_or_gt_of_ne h

theorem exists_cyclic_hollowTriangle :
    ∃ K : OrderedSimplicialComplex (Fin 3),
      K.faces = {s | s.Nonempty ∧ s.card ≤ 2} ∧ ∀ i, K.lt i (i + 1) := by
  have key : ∀ u : Fin 3, ({u, u + 1, u + 1 + 1} : Finset (Fin 3)).card = 3 := by decide
  refine ⟨{ faces := {s | s.Nonempty ∧ s.card ≤ 2}
            isRelLowerSet_faces := fun _ hs =>
              ⟨hs.1, fun _ hts hne => ⟨hne, (Finset.card_le_card hts).trans hs.2⟩⟩
            lt := fun v w => w = v + 1
            exists_mem_of_lt := fun {v w} _ =>
              ⟨{v, w}, ⟨Finset.insert_nonempty _ _, Finset.card_le_two⟩, by simp, by simp⟩
            irrefl := show ∀ v : Fin 3, ¬v = v + 1 by decide
            trans := fun s hs u hu v hv w hw h₁ h₂ => by
              exfalso
              subst h₁ h₂
              have hsub : ({u, u + 1, u + 1 + 1} : Finset (Fin 3)) ⊆ s := by
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl <;> assumption
              have := (Finset.card_le_card hsub).trans hs.2
              rw [key] at this
              omega
            total := fun _ _ v _ w _ hne =>
              (show ∀ v w : Fin 3, v ≠ w → w = v + 1 ∨ v = w + 1 by decide) v w hne }, rfl,
    fun _ => rfl⟩

theorem isSimplicialMap_stdSimplex_eq_id {n : ℕ} (f : Fin (n + 1) → Fin (n + 1))
    (hf : Function.Injective f) (h : (stdSimplex n).IsSimplicialMap (stdSimplex n) f) : f = id :=
  StrictMono.eq_id fun v w hvw => (h.2 v w hvw).resolve_left (hf.ne hvw.ne)

theorem isCombinatorialMap_perm {n : ℕ} (e : Equiv.Perm (Fin (n + 1))) :
    (⊤ : PreAbstractSimplicialComplex (Fin (n + 1))).IsCombinatorialMap ⊤ e :=
  fun _ hs => Finset.Nonempty.image hs e

theorem not_isCombinatorialMap_edge_twoPoints :
    ¬(ofFacets {{0, 1}} : PreAbstractSimplicialComplex (Fin 2)).IsCombinatorialMap
      (ofFacets {{0}, {1}}) id := fun h => by
  have := h {0, 1} (by simp only [ofFacets, Set.mem_ofPred_eq]; decide)
  revert this
  simp only [ofFacets, Set.mem_ofPred_eq, Finset.image_id]
  decide

theorem isSimplicialMap_const :
    (stdSimplex 1).IsSimplicialMap (stdSimplex 1) fun _ => 0 :=
  ⟨fun _ hs => Finset.Nonempty.image hs _, fun _ _ _ => Or.inl rfl⟩

theorem faceMap_stdSimplex {n : ℕ} (i : ℕ) (hi : i < n + 1) :
    (stdSimplex n).faceMap Finset.univ i = Finset.univ.erase ⟨i, hi⟩ := by
  ext v
  have key : ∀ h : DecidablePred fun w : Fin (n + 1) => w < v,
      (@Finset.filter _ (fun w => w < v) h Finset.univ).card = v := fun _ => by
    rw [Finset.filter_gt_eq_Iio, Fin.card_Iio]
  simp only [OrderedSimplicialComplex.faceMap, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_erase, and_true, key]
  exact not_congr ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩

theorem faceMap_faceMap_tetrahedron :
    (stdSimplex 3).faceMap ((stdSimplex 3).faceMap Finset.univ 2) 0 =
      (stdSimplex 3).faceMap ((stdSimplex 3).faceMap Finset.univ 0) 1 := by
  rw [faceMap_stdSimplex 2 (by norm_num), faceMap_stdSimplex 0 (by norm_num)]
  simp only [OrderedSimplicialComplex.faceMap]
  decide +kernel

theorem faceMap_tetrahedron :
    (stdSimplex 3).faceMap Finset.univ 0 = {1, 2, 3} ∧
      (stdSimplex 3).faceMap Finset.univ 1 = {0, 2, 3} ∧
      (stdSimplex 3).faceMap Finset.univ 2 = {0, 1, 3} ∧
      (stdSimplex 3).faceMap Finset.univ 3 = {0, 1, 2} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [faceMap_stdSimplex _ (by norm_num)] <;> decide

theorem orientedBoundary_pos_tetrahedron :
    (stdSimplex 3).orientedBoundary 1 Finset.univ =
      Finsupp.single {1, 2, 3} 1 - Finsupp.single {0, 2, 3} 1 + Finsupp.single {0, 1, 3} 1 -
        Finsupp.single {0, 1, 2} 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := faceMap_tetrahedron
  rw [OrderedSimplicialComplex.orientedBoundary, Finset.card_univ, Fintype.card_fin]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3]
  ext t
  rw [Finsupp.erase_apply]
  split_ifs with ht
  · subst ht
    simp
  · norm_num [sub_eq_add_neg]

theorem orientedBoundary_neg_tetrahedron :
    (stdSimplex 3).orientedBoundary (-1) Finset.univ =
      -Finsupp.single {1, 2, 3} 1 + Finsupp.single {0, 2, 3} 1 - Finsupp.single {0, 1, 3} 1 +
        Finsupp.single {0, 1, 2} 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := faceMap_tetrahedron
  rw [OrderedSimplicialComplex.orientedBoundary, Finset.card_univ, Fintype.card_fin]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3]
  ext t
  rw [Finsupp.erase_apply]
  split_ifs with ht
  · subst ht
    simp
  · norm_num [sub_eq_add_neg]

theorem orientedBoundary_vertex : (stdSimplex 0).orientedBoundary 1 Finset.univ = 0 := by
  have he : (Finset.univ : Finset (Fin 1)).erase ⟨0, by norm_num⟩ = ∅ := by decide
  rw [OrderedSimplicialComplex.orientedBoundary, Finset.card_univ, Fintype.card_fin]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    faceMap_stdSimplex (n := 0) 0 (by norm_num), he, Finsupp.erase_single]

theorem link_vertex_triangle :
    (ofFacets {{0, 1, 2}} : PreAbstractSimplicialComplex (Fin 3)).faceLink {0} =
      ofFacets {{1, 2}} := by
  ext t
  simp only [PreAbstractSimplicialComplex.faceLink, ofFacets, Set.mem_ofPred_eq]
  revert t
  decide +kernel

theorem link_edge_two_triangles :
    (ofFacets {{0, 1, 2}, {0, 1, 3}, {2, 3, 4}} : PreAbstractSimplicialComplex (Fin 5)).faceLink
      {0, 1} = ofFacets {{2}, {3}} := by
  ext t
  simp only [PreAbstractSimplicialComplex.faceLink, ofFacets, Set.mem_ofPred_eq]
  revert t
  decide +kernel

theorem toPreAbstractSimplicialComplex_link {E : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq E] (K : SimplicialComplex ℝ E) (s : Finset E) :
    (K.link s).toPreAbstractSimplicialComplex = K.toPreAbstractSimplicialComplex.faceLink s :=
  PreAbstractSimplicialComplex.ext rfl

theorem link_empty {ι : Type*} [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) :
    K.faceLink ∅ = K :=
  PreAbstractSimplicialComplex.ext
    (Set.ext fun t => by simp [PreAbstractSimplicialComplex.faceLink])

theorem link_univ (n : ℕ) :
    (⊤ : PreAbstractSimplicialComplex (Fin (n + 1))).faceLink Finset.univ = ⊥ := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ⟨fun h => ?_, fun h => h.elim⟩)
  obtain ⟨⟨x, hx⟩, hd, -⟩ := h
  exact absurd hx (Finset.disjoint_left.1 hd (Finset.mem_univ x))

/-- `PreAbstractSimplicialComplex.faceLink`, the link as this module writes it (faces of `K` that
do not meet `σ` and whose union with `σ` is a face), is the link
`PreAbstractSimplicialComplex.link` of Barrett and Westbury's complexes: the two have the same
faces for every complex and every finite set `σ`. -/
theorem faceLink_eq_link {ι : Type*} [DecidableEq ι] (K : PreAbstractSimplicialComplex ι)
    (σ : Finset ι) : K.faceLink σ = K.link σ := by
  refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ⟨fun h => ?_, fun h => ?_⟩)
  · exact ⟨(K.isRelLowerSet_faces h.1).1, h.2.1.symm, by rw [Finset.union_comm]; exact h.2.2⟩
  · exact ⟨(K.isRelLowerSet_faces h.2.2).2 Finset.subset_union_left h.1, h.2.1.symm,
      by rw [Finset.union_comm]; exact h.2.2⟩

theorem isStellarMove_symm {ι : Type*} [DecidableEq ι] {K L : PreAbstractSimplicialComplex ι}
    (h : K.IsStellarMove L) : L.IsStellarMove K :=
  h.symm

theorem not_isStellarMove_self {ι : Type*} [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) :
    ¬K.IsStellarMove K := by
  have key : ¬K.IsStellarSubdivision K := by
    rintro ⟨σ, hσ, a, ha, hK⟩
    have hne := (K.isRelLowerSet_faces hσ).1
    have hmem : {a} ∈ (K.stellarSubdivision σ a).faces :=
      Or.inr ⟨∅, ⟨by rwa [Finset.union_empty],
        fun h => hne.ne_empty (Finset.subset_empty.1 h)⟩, by simp⟩
    rw [← hK] at hmem
    exact ha _ hmem (Finset.mem_singleton_self a)
  exact fun h => h.elim key key

theorem isStellarMove_edge :
    (ofFacets {{0, 1}} : PreAbstractSimplicialComplex (Fin 3)).IsStellarMove
        (ofFacets {{0, 2}, {1, 2}}) ∧
      (ofFacets {{0, 2}, {1, 2}} : PreAbstractSimplicialComplex (Fin 3)).IsStellarMove
        (ofFacets {{0, 1}}) := by
  have hsub : (ofFacets {{0, 1}} : PreAbstractSimplicialComplex (Fin 3)).stellarSubdivision
      {0, 1} 2 = ofFacets {{0, 2}, {1, 2}} := by
    ext t
    simp only [PreAbstractSimplicialComplex.stellarSubdivision, ofFacets, Set.mem_union,
      Set.mem_ofPred_eq, Set.mem_image]
    revert t
    decide +kernel
  have h : (ofFacets {{0, 1}} : PreAbstractSimplicialComplex (Fin 3)).IsStellarSubdivision
      (ofFacets {{0, 2}, {1, 2}}) :=
    ⟨{0, 1}, by simp only [ofFacets, Set.mem_ofPred_eq]; decide, 2,
      by simp only [ofFacets, Set.mem_ofPred_eq]; decide, hsub.symm⟩
  exact ⟨Or.inl h, Or.inr h⟩

theorem reverse_ne_of_card_eq {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {K : SimplicialComplex ℝ E} {n : ℕ} (ω : K.Orientation n) {s : Finset E}
    (hs : s ∈ K.faces) (hc : s.card = n + 1) : ω.reverse ≠ ω := by
  intro h
  have hc' : Fintype.card s = n + 1 := by rw [Fintype.card_coe, hc]
  let e := Fintype.equivFinOfCardEq hc'
  let f : Fin (n + 1) → E := fun i => (e.symm i : E)
  have hf : K.IsOrderedFace f := by
    refine ⟨fun i j hij => e.symm.injective (Subtype.ext hij), ?_⟩
    convert hs
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
    exact ⟨by rintro ⟨i, rfl⟩; exact (e.symm i).2, fun hx => ⟨e ⟨x, hx⟩, by simp⟩⟩
  have h1 : -ω.toFun f = ω.toFun f := congrArg (fun ω' => ω'.toFun f) h
  rcases ω.toFun_eq_one_or f hf with h2 | h2 <;> rw [h2] at h1 <;> norm_num at h1

theorem compactSpace_of_orientedPLManifold {n : ℕ} {M : Type*} [TopologicalSpace M]
    (X : OrientedPLManifold n M) : CompactSpace M := by
  have hK : IsCompact X.complex.space :=
    X.isCombinatorialManifoldWithBoundary.1.isCompact_biUnion fun s _ =>
      s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have := isCompact_iff_compactSpace.1 hK
  exact X.homeo.compactSpace

theorem orientedPLManifold_reverse_ne {n : ℕ} {M : Type*} [TopologicalSpace M]
    (X : OrientedPLManifold n M) (h : ∃ s ∈ X.complex.faces, s.card = n + 1) :
    X.orientation.reverse ≠ X.orientation := by
  obtain ⟨s, hs, hc⟩ := h
  exact reverse_ne_of_card_eq X.orientation hs hc

theorem nonempty_orientedPLManifold_pEmpty (n : ℕ) : Nonempty (OrientedPLManifold n PEmpty) := by
  classical
  have : IsEmpty (⊥ : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 0))).space :=
    Set.isEmpty_coe_sort.2 SimplicialComplex.space_bot
  exact ⟨{ N := 0
           complex := ⊥
           isCombinatorialManifoldWithBoundary :=
             ⟨Set.finite_empty, fun _ hv => (Set.notMem_empty _ hv).elim⟩
           homeo := Homeomorph.empty
           orientation :=
             { toFun := 0
               toFun_eq_zero := fun _ _ => rfl
               toFun_eq_one_or := fun _ hf => (Set.notMem_empty _ hf.2).elim
               toFun_comp_perm := fun _ _ => by simp
               opposite := by intros; simp } }⟩

theorem exists_simplicialManifold_empty (ι : Type*) (n : ℕ) :
    ∃ X : SimplicialManifold ι n, X.faces = ∅ := by
  classical
  refine ⟨{ faces := ∅
            isRelLowerSet_faces := isRelLowerSet_empty
            lt := fun _ _ => False
            exists_mem_of_lt := fun h => h.elim
            irrefl := fun _ h => h
            trans := fun s hs => absurd hs (Set.notMem_empty s)
            total := fun s hs => absurd hs (Set.notMem_empty s)
            isCombinatorialManifoldWithBoundary := ⟨Set.finite_empty.subset fun t ht => by
                obtain ⟨s, hs, -⟩ := ht
                exact absurd hs (Set.notMem_empty s), fun v hv => by
                obtain ⟨s, hs, -⟩ := hv
                exact absurd hs (Set.notMem_empty s)⟩
            orientation :=
              { toFun := 0
                toFun_eq_zero := fun _ _ => rfl
                toFun_eq_one_or := fun f hf => by
                  obtain ⟨s, hs, -⟩ := hf.2
                  exact absurd hs (Set.notMem_empty s)
                toFun_comp_perm := fun _ _ => by simp
                opposite := by intros; simp } }, rfl⟩

lemma image_single_mem_faces {ι : Type*} [DecidableEq ι] (K : PreAbstractSimplicialComplex ι)
    {t : Finset ι} (ht : t ∈ K.faces) :
    t.image (fun i => Finsupp.single i (1 : ℝ)) ∈
      (SimplicialComplex.onFinsupp (𝕜 := ℝ) K).faces :=
  Set.mem_image_of_mem (fun s => s.image fun i => Finsupp.single i (1 : ℝ)) ht

theorem card_eq_one_of_simplicialManifold_zero {ι : Type*} (X : SimplicialManifold ι 0)
    {s : Finset ι} (hs : s ∈ X.faces) : s.card = 1 := by
  classical
  have hne := (X.isRelLowerSet_faces hs).1
  by_contra hc
  obtain ⟨v, hv, w, hw, hvw⟩ :=
    Finset.one_lt_card.1 (lt_of_le_of_ne (Finset.card_pos.2 hne) (Ne.symm hc))
  have hface : ∀ t ⊆ s, t.Nonempty → t ∈ X.faces := fun t ht h =>
    (X.isRelLowerSet_faces hs).2 ht h
  have hV := image_single_mem_faces X.toPreAbstractSimplicialComplex
    (hface {v} (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v))
  have hW := image_single_mem_faces X.toPreAbstractSimplicialComplex
    (hface {w} (Finset.singleton_subset_iff.2 hw) (Finset.singleton_nonempty w))
  have hVW := image_single_mem_faces X.toPreAbstractSimplicialComplex
    (hface {v, w} (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption) (Finset.insert_nonempty _ _))
  rw [Finset.image_singleton] at hV hW
  have hunion : ({v, w} : Finset ι).image (fun i => Finsupp.single i (1 : ℝ)) =
      {Finsupp.single v 1} ∪ {Finsupp.single w 1} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨v, Or.inl rfl, rfl⟩
      · exact ⟨w, Or.inr rfl, rfl⟩
  rw [hunion] at hVW
  have hlk := X.isCombinatorialManifoldWithBoundary.2 (Finsupp.single v 1) hV
  exact Set.eq_empty_iff_forall_notMem.1 hlk {Finsupp.single w 1}
    (And.intro hW (And.intro (Finset.disjoint_singleton.2 fun h =>
      hvw (Finsupp.single_left_injective one_ne_zero h)) hVW))

lemma isOrderedFace_simplexSign {ι : Type*} {n : ℕ} (X : SimplicialManifold ι n)
    {σ : Finset ι} (hσ : σ ∈ X.faces) (hc : σ.card = n + 1) :
    open scoped Classical in
    (SimplicialComplex.onFinsupp (𝕜 := ℝ) X.toPreAbstractSimplicialComplex).IsOrderedFace
      (fun i : Fin (n + 1) =>
        ∑ v ∈ σ.filter fun v => (σ.filter fun w => X.lt w v).card = i,
          Finsupp.single v (1 : ℝ)) := by
  classical
  set r : ι → ℕ := fun v => (σ.filter fun w => X.lt w v).card with hr
  have hbound : ∀ v ∈ σ, r v < n + 1 := fun v hv => hc ▸
    Finset.card_lt_card (Finset.filter_ssubset.2 ⟨v, hv, X.irrefl v⟩)
  have hlt : ∀ v ∈ σ, ∀ w ∈ σ, X.lt v w → r v < r w := by
    intro v hv w hw h
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset ?_).2 ⟨v, ?_, ?_⟩
    · intro u hu
      simp only [Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, X.trans σ hσ u hu.1 v hv w hw hu.2 h⟩
    · simp [hv, h]
    · simp [X.irrefl]
  have hinj : ∀ v ∈ σ, ∀ w ∈ σ, r v = r w → v = w := by
    intro v hv w hw h
    by_contra hne
    rcases X.total σ hσ v hv w hw hne with h' | h'
    · exact (hlt v hv w hw h').ne h
    · exact (hlt w hw v hv h').ne' h
  have hsurj : ∀ i : Fin (n + 1), ∃ v ∈ σ, r v = i := fun i => by
    obtain ⟨v, hv, hri⟩ := Finset.surj_on_of_inj_on_of_card_le (t := Finset.range (n + 1))
      (fun v _ => r v) (fun v hv => Finset.mem_range.2 (hbound v hv))
      (fun a b ha hb h => hinj a ha b hb h) (by simp [hc]) i (Finset.mem_range.2 i.2)
    exact ⟨v, hv, hri.symm⟩
  choose g hg hrg using hsurj
  have hfil : ∀ i : Fin (n + 1), (σ.filter fun v => r v = i) = {g i} := fun i => by
    ext v
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => hinj v h.1 (g i) (hg i) (h.2.trans (hrg i).symm),
      fun h => h ▸ ⟨hg i, hrg i⟩⟩
  have hf : (fun i : Fin (n + 1) => ∑ v ∈ σ.filter fun v => r v = i, Finsupp.single v (1 : ℝ)) =
      fun i => Finsupp.single (g i) 1 := funext fun i => by rw [hfil, Finset.sum_singleton]
  simp only [hr] at hf
  rw [hf]
  refine ⟨fun i j hij => ?_, ?_⟩
  · have := Finsupp.single_left_injective (one_ne_zero (α := ℝ)) hij
    exact Fin.ext ((hrg i).symm.trans (this ▸ hrg j))
  · have : Finset.univ.image (fun i => Finsupp.single (g i) (1 : ℝ)) =
        σ.image fun v => Finsupp.single v (1 : ℝ) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨g i, hg i, rfl⟩
      · rintro ⟨v, hv, rfl⟩
        refine ⟨⟨r v, hbound v hv⟩, ?_⟩
        rw [hinj _ (hg _) v hv (hrg _)]
    rw [this]
    exact Set.mem_image_of_mem (fun s => s.image fun i => Finsupp.single i (1 : ℝ)) hσ

open scoped Classical in
theorem simplexSign_reverse {ι : Type*} {n : ℕ} (X : SimplicialManifold ι n) {σ : Finset ι}
    (hσ : σ ∈ X.faces) (hc : σ.card = n + 1) :
    SimplicialManifold.simplexSign { X with orientation := X.orientation.reverse } σ =
      -X.simplexSign σ := by
  have hf := isOrderedFace_simplexSign X hσ hc
  unfold SimplicialManifold.simplexSign
  simp only [SimplicialComplex.Orientation.reverse]
  rcases X.orientation.toFun_eq_one_or _ hf with h | h <;> simp only [h] <;> decide

open scoped Classical in
theorem simplexSign_eq_toFun {ι : Type*} {n : ℕ} (X : SimplicialManifold ι n) {σ : Finset ι}
    (hσ : σ ∈ X.faces) (f : Fin (n + 1) → ι) (hf : Function.Injective f)
    (himg : Finset.univ.image f = σ) (hlt : ∀ i j, i < j → X.lt (f i) (f j)) :
    (X.simplexSign σ : ℤ) = X.orientation.toFun fun i => Finsupp.single (f i) (1 : ℝ) := by
  have hmem : ∀ i, f i ∈ σ := fun i => himg ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
  have hlt_iff : ∀ i j, X.lt (f j) (f i) ↔ j < i := fun i j => by
    refine ⟨fun h => ?_, hlt j i⟩
    rcases lt_trichotomy j i with hji | rfl | hij
    · exact hji
    · exact absurd h (X.irrefl _)
    · exact absurd (X.trans σ hσ _ (hmem i) _ (hmem j) _ (hmem i) (hlt i j hij) h) (X.irrefl _)
  have hrank : ∀ i, (σ.filter fun w => X.lt w (f i)).card = i := fun i => by
    rw [← himg, Finset.filter_image, Finset.card_image_of_injective _ hf]
    simp only [hlt_iff, Finset.filter_gt_eq_Iio, Fin.card_Iio]
  have hfil : ∀ i : Fin (n + 1),
      (σ.filter fun v => (σ.filter fun w => X.lt w v).card = i) = {f i} := fun i => by
    ext v
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hv, hr⟩ => ?_, fun h => h ▸ ⟨hmem i, hrank i⟩⟩
    rw [← himg] at hv
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
    rw [hrank] at hr
    rw [Fin.ext hr]
  have hg : (fun i : Fin (n + 1) => ∑ v ∈ σ.filter fun v => (σ.filter fun w => X.lt w v).card = i,
      Finsupp.single v (1 : ℝ)) = fun i => Finsupp.single (f i) 1 :=
    funext fun i => by rw [hfil, Finset.sum_singleton]
  have hc : σ.card = n + 1 := by rw [← himg, Finset.card_image_of_injective _ hf]; simp
  have hof := isOrderedFace_simplexSign X hσ hc
  rw [hg] at hof
  unfold SimplicialManifold.simplexSign
  rw [hg]
  rcases X.orientation.toFun_eq_one_or _ hof with h | h <;> simp [h]

open scoped Classical in
def point {ι : Type*} (v : ι) (hv : ∀ w, w = v) : SimplicialManifold ι 0 where
  toPreAbstractSimplicialComplex := ⊤
  lt _ _ := False
  exists_mem_of_lt h := h.elim
  irrefl _ h := h
  trans _ _ _ _ _ _ _ _ h := h.elim
  total _ _ a _ b _ h := absurd ((hv a).trans (hv b).symm) h
  isCombinatorialManifoldWithBoundary :=
    ⟨((Set.finite_singleton {v}).subset fun s hs => Finset.eq_singleton_iff_unique_mem.2
        ⟨hv hs.choose ▸ hs.choose_spec, fun x _ => hv x⟩).image _, fun x hx => by
      ext t
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨ht, hd, -⟩
      obtain ⟨s, ⟨a, ha⟩, rfl⟩ := ht
      obtain ⟨s', ⟨b, hb⟩, hs'⟩ := hx
      have hx' : Finsupp.single b (1 : ℝ) ∈ ({x} : Finset _) :=
        hs' ▸ Finset.mem_image_of_mem _ hb
      rw [Finset.mem_singleton] at hx'
      refine Finset.disjoint_left.1 hd (Finset.mem_singleton_self x) ?_
      rw [← hx', (hv b).trans (hv a).symm]
      exact Finset.mem_image_of_mem _ ha⟩
  orientation :=
    { toFun := fun f => if (SimplicialComplex.onFinsupp (𝕜 := ℝ)
        (⊤ : PreAbstractSimplicialComplex ι)).IsOrderedFace f then 1 else 0
      toFun_eq_zero := fun _ hf => if_neg hf
      toFun_eq_one_or := fun _ hf => Or.inl (if_pos hf)
      toFun_comp_perm := fun f σ => by
        rw [Subsingleton.elim (α := Equiv.Perm (Fin 1)) σ 1]
        simp
      opposite := fun _ _ g _ hg => by
        rw [Finset.univ_eq_empty, Finset.image_empty] at hg
        exact absurd hg fun h => (SimplicialComplex.nonempty_of_mem_faces h).ne_empty rfl }

open scoped Classical in
theorem simplexSign_point {ι : Type*} (v : ι) (hv : ∀ w, w = v) :
    (point v hv).simplexSign {v} = 1 ∧
      SimplicialManifold.simplexSign
        { point v hv with orientation := (point v hv).orientation.reverse } {v} = -1 := by
  have hσ : ({v} : Finset ι) ∈ (point v hv).faces := by
    show ({v} : Finset ι).Nonempty
    exact Finset.singleton_nonempty v
  have key : (point v hv).simplexSign {v} = 1 := by
    have h := simplexSign_eq_toFun (point v hv) hσ (fun _ => v)
      (fun i j _ => Subsingleton.elim (α := Fin 1) i j) (by simp)
      (fun i j h => absurd h (by simp [Subsingleton.elim (α := Fin 1) i j]))
    have hof : (SimplicialComplex.onFinsupp (𝕜 := ℝ)
        (⊤ : PreAbstractSimplicialComplex ι)).IsOrderedFace fun _ : Fin 1 => Finsupp.single v 1 :=
      ⟨fun i j _ => Subsingleton.elim (α := Fin 1) i j, by
        rw [Finset.image_const Finset.univ_nonempty,
          ← Finset.image_singleton (fun i => Finsupp.single i (1 : ℝ)) v]
        exact Set.mem_image_of_mem _ (Finset.singleton_nonempty v)⟩
    exact Units.ext (h.trans (if_pos hof))
  refine ⟨key, ?_⟩
  rw [simplexSign_reverse (point v hv) hσ (Finset.card_singleton v), key]

def tetrahedron : OrderedSimplicialComplex (Fin 4) := stdSimplex 3

def tetrahedronBoundary : OrderedSimplicialComplex (Fin 4) where
  faces := {s | s.Nonempty ∧ s ≠ Finset.univ}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, by rintro rfl; exact hs.2 (Finset.univ_subset_iff.1 hts)⟩⟩
  lt v w := v < w
  exists_mem_of_lt {v w} _ := ⟨{v, w}, ⟨Finset.insert_nonempty _ _,
    (by decide : ∀ v w : Fin 4, ({v, w} : Finset (Fin 4)) ≠ Finset.univ) v w⟩, by simp, by simp⟩
  irrefl := lt_irrefl
  trans := by intros; apply lt_trans <;> assumption
  total _ _ _ _ _ _ h := lt_or_gt_of_ne h

theorem tetrahedronBoundary_faces :
    ({1, 2, 3} : Finset (Fin 4)) ∈ tetrahedronBoundary.faces ∧
      ({0, 1, 2} : Finset (Fin 4)) ∈ tetrahedronBoundary.faces ∧
      Finset.univ ∉ tetrahedronBoundary.faces :=
  ⟨show ({1, 2, 3} : Finset (Fin 4)).Nonempty ∧ ({1, 2, 3} : Finset (Fin 4)) ≠ Finset.univ from
      ⟨by decide, by decide⟩,
    show ({0, 1, 2} : Finset (Fin 4)).Nonempty ∧ ({0, 1, 2} : Finset (Fin 4)) ≠ Finset.univ from
      ⟨by decide, by decide⟩,
    fun h => h.2 rfl⟩

theorem tetrahedronBoundary_lt : tetrahedronBoundary.lt 0 1 ∧ tetrahedronBoundary.lt 2 3 ∧
    ¬tetrahedronBoundary.lt 1 0 :=
  ⟨show (0 : Fin 4) < 1 by decide, show (2 : Fin 4) < 3 by decide, show ¬(1 : Fin 4) < 0 by decide⟩

theorem preAbstractSimplicialComplex_faces_agreement {ι : Type*} (S : Set (Finset ι)) :
    (∃ K : PreAbstractSimplicialComplex ι, K.faces = S) ↔
      (∀ s ∈ S, s.Nonempty) ∧ ∀ s ∈ S, ∀ t ⊆ s, t.Nonempty → t ∈ S := by
  constructor
  · rintro ⟨K, rfl⟩
    exact ⟨fun s hs => (K.isRelLowerSet_faces hs).1, fun s hs t hts ht =>
      (K.isRelLowerSet_faces hs).2 hts ht⟩
  · rintro ⟨hne, hdown⟩
    exact ⟨⟨S, fun s hs => ⟨hne s hs, fun t hts ht => hdown s hs t hts ht⟩⟩, rfl⟩

theorem abstractSimplicialComplex_faces_agreement {ι : Type*} (S : Set (Finset ι)) :
    (∃ K : AbstractSimplicialComplex ι, K.faces = S) ↔
      (∀ s ∈ S, s.Nonempty) ∧ (∀ s ∈ S, ∀ t ⊆ s, t.Nonempty → t ∈ S) ∧ ∀ v : ι, {v} ∈ S := by
  constructor
  · rintro ⟨K, rfl⟩
    exact ⟨fun s hs => (K.isRelLowerSet_faces hs).1, fun s hs t hts ht =>
      (K.isRelLowerSet_faces hs).2 hts ht, K.singleton_mem⟩
  · rintro ⟨hne, hdown, hsing⟩
    exact ⟨⟨⟨S, fun s hs => ⟨hne s hs, fun t hts ht => hdown s hs t hts ht⟩⟩, hsing⟩, rfl⟩

theorem stellarSubdivision_edge_agreement :
    (ofFacets {{0, 1}} : PreAbstractSimplicialComplex (Fin 3)).stellarSubdivision {0, 1} 2 =
      ofFacets {{0, 2}, {1, 2}} := by
  ext t
  simp only [PreAbstractSimplicialComplex.stellarSubdivision, ofFacets, Set.mem_union,
    Set.mem_ofPred_eq, Set.mem_image]
  revert t
  decide +kernel

theorem stellarSubdivision_edge_triangle_agreement :
    (ofFacets {{0, 1, 2}} : PreAbstractSimplicialComplex (Fin 4)).stellarSubdivision {0, 1} 3 =
      ofFacets {{0, 2, 3}, {1, 2, 3}} := by
  ext t
  simp only [PreAbstractSimplicialComplex.stellarSubdivision, ofFacets, Set.mem_union,
    Set.mem_ofPred_eq, Set.mem_image]
  revert t
  decide +kernel

theorem not_isCombinatorialMap_edge_twoPoints_of_faces :
    ∀ K L : PreAbstractSimplicialComplex (Fin 2), K.faces = {s | s.Nonempty} →
      L.faces = {s | s.card = 1} → ¬K.IsCombinatorialMap L id := by
  intro K L hK hL h
  have := h {0, 1} (by rw [hK]; exact Finset.insert_nonempty _ _)
  rw [hL, Finset.image_id] at this
  exact absurd this (by decide)

/-- A simplicial map carries every simplex to a simplex, not only the vertices and the edges:
the identity of the vertices is not a simplicial map from an ordered triangle to an ordered
boundary of the triangle, although it sends vertices to vertices and may well respect the
orders. -/
theorem not_isSimplicialMap_triangle_boundary_of_faces :
    ∀ K L : OrderedSimplicialComplex (Fin 3), K.faces = {s | s.Nonempty} →
      L.faces = {s | s.Nonempty ∧ s.card ≤ 2} → ¬K.IsSimplicialMap L id := by
  intro K L hK hL h
  have := h.1 Finset.univ (by rw [hK]; exact Finset.univ_nonempty)
  rw [hL, Finset.image_id] at this
  exact absurd this.2 (by decide)

theorem isSimplicialMap_const_of_faces :
    ∀ K : OrderedSimplicialComplex (Fin 2), K.faces = {s | s.Nonempty} →
      K.IsSimplicialMap K fun _ => 0 := by
  intro K hK
  refine ⟨fun s hs => ?_, fun _ _ _ => Or.inl rfl⟩
  rw [hK] at hs ⊢
  exact hs.image _

theorem not_isSimplicialMap_rev :
    ∀ K : OrderedSimplicialComplex (Fin 2), (∀ v w, K.lt v w ↔ v < w) →
      ¬K.IsSimplicialMap K Fin.rev := by
  intro K hK h
  rcases h.2 0 1 ((hK 0 1).2 (by decide)) with h' | h'
  · exact absurd h' (by decide)
  · exact absurd ((hK _ _).1 h') (by decide)

theorem faceMap_univ_of_lt {n : ℕ} (K : OrderedSimplicialComplex (Fin (n + 1)))
    (hK : ∀ v w, K.lt v w ↔ v < w) (i : ℕ) (hi : i < n + 1) :
    K.faceMap Finset.univ i = Finset.univ.erase ⟨i, hi⟩ := by
  ext v
  have key : ∀ h : DecidablePred fun w => K.lt w v,
      (@Finset.filter _ (fun w => K.lt w v) h Finset.univ).card = v := fun _ => by
    rw [Finset.filter_congr (q := fun w => w < v) (fun w _ => hK w v),
      Finset.filter_gt_eq_Iio, Fin.card_Iio]
  simp only [OrderedSimplicialComplex.faceMap, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_erase, and_true, key]
  exact not_congr ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩

theorem faceMap_zero_of_lt :
    ∀ K : OrderedSimplicialComplex (Fin 3), (∀ v w, K.lt v w ↔ v < w) →
      K.faceMap Finset.univ 0 = {1, 2} := by
  intro K hK
  rw [faceMap_univ_of_lt K hK 0 (by norm_num)]
  decide

theorem orientedBoundary_edge :
    ∀ K : OrderedSimplicialComplex (Fin 2), (∀ v w, K.lt v w ↔ v < w) →
      K.orientedBoundary 1 Finset.univ = Finsupp.single {1} 1 - Finsupp.single {0} 1 := by
  intro K hK
  have h0 : K.faceMap Finset.univ 0 = {1} := by
    rw [faceMap_univ_of_lt K hK 0 (by norm_num)]; decide
  have h1 : K.faceMap Finset.univ 1 = {0} := by
    rw [faceMap_univ_of_lt K hK 1 (by norm_num)]; decide
  rw [OrderedSimplicialComplex.orientedBoundary, Finset.card_univ, Fintype.card_fin]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1]
  ext t
  rw [Finsupp.erase_apply]
  split_ifs with ht
  · subst ht
    simp
  · norm_num [sub_eq_add_neg]

theorem orientedBoundary_point :
    ∀ K : OrderedSimplicialComplex (Fin 1), K.orientedBoundary 1 Finset.univ = 0 := by
  intro K
  have he : K.faceMap Finset.univ 0 = ∅ := by
    ext v
    simp only [OrderedSimplicialComplex.faceMap, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_not]
    exact Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun w hw => by
      simp only [Finset.mem_filter, Subsingleton.elim w v] at hw; exact K.irrefl v hw.2)
  rw [OrderedSimplicialComplex.orientedBoundary, Finset.card_univ, Fintype.card_fin]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, he, Finsupp.erase_single]

theorem link_vertex_edge :
    ∀ K : PreAbstractSimplicialComplex (Fin 2), K.faces = {s | s.Nonempty} →
      (K.faceLink {0}).faces = {{1}} := by
  intro K hK
  ext t
  simp only [PreAbstractSimplicialComplex.faceLink, hK, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  revert t
  decide

theorem link_vertex_twoPoints :
    ∀ K : PreAbstractSimplicialComplex (Fin 2), K.faces = {s | s.card = 1} →
      (K.faceLink {0}).faces = ∅ := by
  intro K hK
  ext t
  simp only [PreAbstractSimplicialComplex.faceLink, hK, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
    iff_false]
  revert t
  decide

theorem isStellarMove_edge_of_faces :
    ∀ K L : PreAbstractSimplicialComplex (Fin 3), K.faces = {t | t.Nonempty ∧ t ⊆ {0, 1}} →
      L.faces = {t | t.Nonempty ∧ (t ⊆ {0, 2} ∨ t ⊆ {1, 2})} → L.IsStellarMove K := by
  intro K L hK hL
  refine Or.inr ⟨{0, 1}, by rw [hK]; decide, 2, fun t ht h2 => ?_, ?_⟩
  · rw [hK] at ht
    exact absurd (ht.2 h2) (by decide)
  refine PreAbstractSimplicialComplex.ext (Set.ext fun t => ?_)
  rw [hL]
  simp only [PreAbstractSimplicialComplex.stellarSubdivision, hK, Set.mem_union,
    Set.mem_ofPred_eq, Set.mem_image]
  revert t
  decide +kernel

theorem not_isStellarMove_self_fin_one :
    ∀ K : PreAbstractSimplicialComplex (Fin 1), ¬K.IsStellarMove K :=
  fun K => not_isStellarMove_self K

theorem orientedPLManifold_unit_reverse_ne :
    ∀ X : OrientedPLManifold 0 Unit, X.orientation.reverse ≠ X.orientation := by
  intro X
  obtain ⟨s, hs, -⟩ := SimplicialComplex.mem_space_iff.1 (X.homeo.symm ()).2
  obtain ⟨v, hv⟩ := X.complex.nonempty_of_mem_faces hs
  exact orientedPLManifold_reverse_ne X ⟨{v}, X.complex.down_closed hs
    (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v), Finset.card_singleton v⟩

theorem pair_notMem_simplicialManifold_zero :
    ∀ X : SimplicialManifold (Fin 2) 0, ({0, 1} : Finset (Fin 2)) ∉ X.faces := by
  intro X h
  have := card_eq_one_of_simplicialManifold_zero X h
  rw [Finset.card_pair (by decide)] at this
  exact absurd this (by decide)

def triangleCyclic : OrderedSimplicialComplex (Fin 4) where
  faces := {s | s.Nonempty ∧ (s ⊆ {0, 1, 2} ∨ s ⊆ {2, 3} ∨ s ⊆ {0, 3})}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, hs.2.imp hts.trans (Or.imp hts.trans hts.trans)⟩⟩
  lt v w := (v, w) ∈ ({(0, 1), (1, 2), (0, 2), (2, 3), (3, 0)} : Finset (Fin 4 × Fin 4))
  exists_mem_of_lt {v w} h := ⟨{v, w}, (by decide : ∀ v w : Fin 4,
      (v, w) ∈ ({(0, 1), (1, 2), (0, 2), (2, 3), (3, 0)} : Finset (Fin 4 × Fin 4)) →
        ({v, w} : Finset (Fin 4)).Nonempty ∧ ({v, w} ⊆ ({0, 1, 2} : Finset (Fin 4)) ∨
          {v, w} ⊆ ({2, 3} : Finset (Fin 4)) ∨ {v, w} ⊆ ({0, 3} : Finset (Fin 4)))) v w h,
    by simp, by simp⟩
  irrefl := by decide
  trans := by simp only [Set.mem_ofPred_eq]; decide
  total := by simp only [Set.mem_ofPred_eq, ne_eq, ← or_iff_not_imp_left]; decide

theorem faceMap_faceMap_triangleCyclic :
    ∀ i j : ℕ, i < j → j ≤ 2 →
      triangleCyclic.faceMap (triangleCyclic.faceMap {0, 1, 2} j) i =
        triangleCyclic.faceMap (triangleCyclic.faceMap {0, 1, 2} i) (j - 1) := by
  have hf : ∀ (σ : Finset (Fin 4)) (i : ℕ), triangleCyclic.faceMap σ i =
      σ.filter fun v => (σ.filter fun w =>
        (w, v) ∈ ({(0, 1), (1, 2), (0, 2), (2, 3), (3, 0)} : Finset (Fin 4 × Fin 4))).card ≠ i := by
    intro σ i
    unfold OrderedSimplicialComplex.faceMap
    congr!
  intro i j hij hj
  interval_cases j <;> interval_cases i <;> simp only [hf] <;> decide

theorem faceMap_triangleCyclic :
    triangleCyclic.faceMap {0, 1, 2} 0 = {1, 2} ∧ triangleCyclic.faceMap {0, 1, 2} 2 = {0, 1} ∧
      triangleCyclic.faceMap {0, 3} 0 = {0} ∧ triangleCyclic.faceMap {0, 3} 1 = {3} := by
  have hf : ∀ (σ : Finset (Fin 4)) (i : ℕ), triangleCyclic.faceMap σ i =
      σ.filter fun v => (σ.filter fun w =>
        (w, v) ∈ ({(0, 1), (1, 2), (0, 2), (2, 3), (3, 0)} : Finset (Fin 4 × Fin 4))).card ≠ i := by
    intro σ i
    unfold OrderedSimplicialComplex.faceMap
    congr!
  simp only [hf]
  decide

theorem triangleCyclic_not_globallyOrdered :
    (¬∃ r : Fin 4 → Fin 4 → Prop, IsStrictOrder (Fin 4) r ∧
        ∀ v w, triangleCyclic.lt v w → r v w) ∧
      (∃ r : Fin 4 → Fin 4 → Prop, IsStrictOrder (Fin 4) r ∧
        ∀ v w, tetrahedronBoundary.lt v w → r v w) ∧
      ({1, 3} : Finset (Fin 4)) ∉ triangleCyclic.faces ∧
      ¬triangleCyclic.lt 1 3 ∧ ¬triangleCyclic.lt 3 1 ∧
      triangleCyclic.lt 2 3 ∧ triangleCyclic.lt 3 0 ∧ ¬triangleCyclic.lt 2 0 := by
  have hlt : ∀ v w, triangleCyclic.lt v w ↔
      (v, w) ∈ ({(0, 1), (1, 2), (0, 2), (2, 3), (3, 0)} : Finset (Fin 4 × Fin 4)) :=
    fun _ _ => Iff.rfl
  have hfaces : ∀ s, s ∈ triangleCyclic.faces ↔
      s.Nonempty ∧ (s ⊆ {0, 1, 2} ∨ s ⊆ {2, 3} ∨ s ⊆ {0, 3}) := fun _ => Iff.rfl
  simp only [hlt, hfaces]
  refine ⟨?_, ⟨(· < ·), inferInstance, fun _ _ h => h⟩, by decide⟩
  rintro ⟨r, hr, h⟩
  have h02 := h 0 2 (by decide)
  have h23 := h 2 3 (by decide)
  have h30 := h 3 0 (by decide)
  exact hr.irrefl 0 (hr.trans _ _ _ (hr.trans _ _ _ h02 h23) h30)

end SimplicialManifold.Sanity

open Set Geometry Geometry.SimplicialComplex

noncomputable section

namespace QT.Witnesses.Topology.PiecewiseLinear.SimplicialManifold

lemma mem_convexHull_image_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Type*}
    [AddCommGroup M] [Module ℝ M] [DecidableEq M]
    (b : ι → M) (coord : M → ι → ℝ) (hc1 : ∀ w, coord (∑ i, w i • b i) = w)
    (hc2 : ∀ x, x = ∑ i, coord x i • b i) (u : Finset ι) (x : M) :
    x ∈ convexHull ℝ (↑(u.image b) : Set M) ↔
      (∀ i, 0 ≤ coord x i) ∧ (∀ i ∉ u, coord x i = 0) ∧ ∑ i, coord x i = 1 := by
  constructor
  · intro hx
    refine (convexHull_min (t := {y | (∀ i, 0 ≤ coord y i) ∧ (∀ i ∉ u, coord y i = 0) ∧
      ∑ i, coord y i = 1}) ?_ ?_) hx
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      have hb : b i = ∑ j, (Pi.single i 1 : ι → ℝ) j • b j := by
        rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
        simp
      rw [hb, mem_ofPred_eq, hc1]
      refine ⟨fun j => ?_, fun j hj => ?_, by simp⟩
      · by_cases h : j = i <;> simp [h]
      · have : j ≠ i := fun h => hj (h ▸ hi)
        simp [this]
    · intro y hy z hz a c ha hc hac
      have hyz : a • y + c • z = ∑ i, (a * coord y i + c * coord z i) • b i := by
        conv_lhs => rw [hc2 y, hc2 z]
        simp only [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, add_smul]
      simp only [mem_ofPred_eq] at hy hz ⊢
      rw [hyz, hc1]
      refine ⟨fun i => add_nonneg (mul_nonneg ha (hy.1 i)) (mul_nonneg hc (hz.1 i)),
        fun i hi => by simp [hy.2.1 i hi, hz.2.1 i hi], ?_⟩
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hy.2.2, hz.2.2]
      linarith
  · rintro ⟨h0, hu, h1⟩
    have hsum : ∑ i ∈ u, coord x i = 1 := by
      rw [← h1]; exact Finset.sum_subset (Finset.subset_univ u) (fun i _ hi => hu i hi)
    have hmem := Finset.centerMass_mem_convexHull u (w := coord x) (z := b)
      (fun i _ => h0 i) (by rw [hsum]; norm_num)
      (fun i hi => Finset.mem_coe.2 (Finset.mem_image_of_mem b hi))
    convert hmem
    rw [Finset.centerMass, hsum, inv_one, one_smul]
    conv_lhs => rw [hc2 x]
    exact (Finset.sum_subset (Finset.subset_univ u) (fun i _ hi => by simp [hu i hi])).symm

abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

def e (k : Fin 3) : E3 := EuclideanSpace.single k 1

lemma e_apply (k j : Fin 3) : e k j = if j = k then 1 else 0 := by
  simp [e, PiLp.single_apply]

lemma sum_smul_e_apply (w : Fin 3 → ℝ) (j : Fin 3) : (∑ i, w i • e i) j = w j := by
  simp [e_apply]

lemma eq_sum_e (p : E3) : p = ∑ i, p i • e i := by
  ext j; rw [sum_smul_e_apply]

lemma e_injective : Function.Injective e := fun a b h => by
  have := congrArg (fun p : E3 => p b) h
  by_contra hab
  simp [e_apply, Ne.symm hab] at this

lemma mem_hull_e (u : Finset (Fin 3)) (p : E3) :
    p ∈ convexHull ℝ (↑(u.image e) : Set E3) ↔
      (∀ i, 0 ≤ p i) ∧ (∀ i ∉ u, p i = 0) ∧ ∑ i, p i = 1 :=
  mem_convexHull_image_iff e (fun p i => p i) (fun w => funext (sum_smul_e_apply w)) eq_sum_e u p

def triAbstract : PreAbstractSimplicialComplex E3 where
  faces := {s | ∃ u : Finset (Fin 3), u.Nonempty ∧ s = u.image e}
  isRelLowerSet_faces := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨hu.image e, fun t hts ht => ?_⟩
    obtain ⟨u', -, rfl⟩ := Finset.subset_image_iff.1 hts
    exact ⟨u', Finset.image_nonempty.1 ht, rfl⟩

def tri : SimplicialComplex ℝ E3 :=
  ofAffineIndependent triAbstract (by
    have hli : LinearIndependent ℝ e := by
      have h : ⇑(EuclideanSpace.basisFun (Fin 3) ℝ) = e := funext fun k => by simp [e]
      exact h ▸ (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.linearIndependent
    refine hli.affineIndependent.range.mono fun x hx => ?_
    simp only [mem_iUnion, Finset.mem_coe] at hx
    obtain ⟨_, ⟨u, -, rfl⟩, hx⟩ := hx
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    exact mem_range_self k)

lemma mem_tri_faces {s : Finset E3} :
    s ∈ tri.faces ↔ ∃ u : Finset (Fin 3), u.Nonempty ∧ s = u.image e :=
  Iff.rfl

lemma tri_faces_finite : tri.faces.Finite :=
  (Set.finite_univ.image fun u : Finset (Fin 3) => u.image e).subset
    fun _ ⟨u, _, h⟩ => ⟨u, trivial, h.symm⟩

lemma sum_three (f : Fin 3 → ℝ) (k : Fin 3) : ∑ i, f i = f k + f (k + 1) + f (k + 2) := by
  rw [Fin.sum_univ_three]; fin_cases k <;> simp <;> ring

lemma exists_not_mem_of_card_lt {u : Finset (Fin 3)} (h : u.card < 3) : ∃ k, k ∉ u := by
  by_contra hk
  push Not at hk
  have : u = Finset.univ := Finset.eq_univ_iff_forall.2 hk
  rw [this, Finset.card_univ, Fintype.card_fin] at h
  exact lt_irrefl _ h

lemma card_image_e (u : Finset (Fin 3)) : (u.image e).card = u.card :=
  Finset.card_image_of_injective u e_injective

lemma card_erase_univ (k : Fin 3) : (Finset.univ.erase k).card = 2 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]

lemma tri_space : tri.space = {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} := by
  ext p
  simp only [space, mem_iUnion, exists_prop, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨u, -, rfl⟩, hp⟩
    obtain ⟨h0, -, h1⟩ := (mem_hull_e u p).1 hp
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨_, ⟨Finset.univ, Finset.univ_nonempty, rfl⟩,
      (mem_hull_e _ p).2 ⟨h0, fun i hi => absurd (Finset.mem_univ i) hi, h1⟩⟩

lemma tri_boundary_space :
    (tri.boundary 2).space = {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∃ k, p k = 0} := by
  ext p
  simp only [space, mem_iUnion, exists_prop, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨⟨u, -, rfl⟩, u', -, hsub, hcard, -⟩, hp⟩
    have hu : u.card < 3 := by
      rw [← card_image_e]; exact lt_of_le_of_lt (Finset.card_le_card hsub) (by omega)
    obtain ⟨k, hk⟩ := exists_not_mem_of_card_lt hu
    obtain ⟨h0, hz, h1⟩ := (mem_hull_e u p).1 hp
    exact ⟨h0, h1, k, hz k hk⟩
  · rintro ⟨h0, h1, k, hk⟩
    have hne : (Finset.univ.erase k).Nonempty := by
      rw [← Finset.card_pos, card_erase_univ]; norm_num
    refine ⟨(Finset.univ.erase k).image e,
      ⟨⟨_, hne, rfl⟩, _, ⟨_, hne, rfl⟩, subset_rfl, by rw [card_image_e, card_erase_univ], ?_⟩,
      (mem_hull_e _ p).2 ⟨h0, fun i hi => ?_, h1⟩⟩
    · refine ⟨Finset.univ.image e, ⟨⟨_, Finset.univ_nonempty, rfl⟩,
        Finset.image_subset_image (Finset.erase_subset _ _), by simp [card_image_e]⟩, ?_⟩
      rintro _ ⟨⟨v, -, rfl⟩, -, hv⟩
      rw [card_image_e] at hv
      rw [Finset.eq_univ_of_card v (by simpa using hv)]
    · simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, not_not] at hi
      exact hi ▸ hk

lemma tri_link_space (k : Fin 3) :
    (tri.link {e k}).space = {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ p k = 0} := by
  ext p
  simp only [space, mem_iUnion, exists_prop, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨⟨u, -, rfl⟩, hdis, -⟩, hp⟩
    obtain ⟨h0, hz, h1⟩ := (mem_hull_e u p).1 hp
    refine ⟨h0, h1, hz k fun hk => ?_⟩
    exact Finset.disjoint_singleton_left.1 hdis (Finset.mem_image_of_mem e hk)
  · rintro ⟨h0, h1, hk⟩
    have hne : (Finset.univ.erase k).Nonempty := by
      rw [← Finset.card_pos, card_erase_univ]; norm_num
    refine ⟨(Finset.univ.erase k).image e, ⟨⟨_, hne, rfl⟩, ?_, ?_⟩,
      (mem_hull_e _ p).2 ⟨h0, fun i hi => ?_, h1⟩⟩
    · rw [Finset.disjoint_singleton_left]
      intro h
      obtain ⟨j, hj, hje⟩ := Finset.mem_image.1 h
      exact (Finset.mem_erase.1 hj).1 (e_injective hje)
    · refine ⟨insert k (Finset.univ.erase k), Finset.insert_nonempty _ _, ?_⟩
      rw [Finset.image_insert, Finset.insert_eq]
    · simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, not_not] at hi
      exact hi ▸ hk

lemma mem_hull_single {ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq (ι →₀ ℝ)]
    (u : Finset ι) (x : ι →₀ ℝ) :
    x ∈ convexHull ℝ (↑(u.image fun i => Finsupp.single i (1 : ℝ)) : Set (ι →₀ ℝ)) ↔
      (∀ i, 0 ≤ x i) ∧ (∀ i ∉ u, x i = 0) ∧ ∑ i, x i = 1 := by
  refine mem_convexHull_image_iff (fun i => Finsupp.single i (1 : ℝ)) (fun x i => x i)
    (fun w => funext fun j => ?_) (fun x => ?_) u x
  · simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  · ext j; simp

lemma stdSimplex_one_space :
    (stdSimplex 1).space = {y : Fin 2 →₀ ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1} := by
  ext y
  simp only [space, mem_iUnion, exists_prop, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨u, -, rfl⟩, hy⟩
    obtain ⟨h0, -, h1⟩ := (mem_hull_single u y).1 hy
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨_, ⟨Finset.univ, Finset.univ_nonempty, rfl⟩,
      (mem_hull_single _ y).2 ⟨h0, fun i hi => absurd (Finset.mem_univ i) hi, h1⟩⟩

lemma stdSimplex_one_faces_finite : (stdSimplex 1).faces.Finite :=
  (Set.toFinite (⊤ : PreAbstractSimplicialComplex (Fin 2)).faces).image _

lemma mem_tri_link_space {k : Fin 3} {p : E3} :
    p ∈ (tri.link {e k}).space ↔ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ p k = 0 := by
  rw [tri_link_space]; rfl

lemma mem_stdSimplex_one_space {y : Fin 2 →₀ ℝ} :
    y ∈ (stdSimplex 1).space ↔ (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 := by
  rw [stdSimplex_one_space]; rfl

def linkA (k : Fin 3) : E3 →ₗ[ℝ] (Fin 2 →₀ ℝ) :=
  (EuclideanSpace.proj (k + 1) : E3 →L[ℝ] ℝ).toLinearMap.smulRight (Finsupp.single 0 1) +
    (EuclideanSpace.proj (k + 2) : E3 →L[ℝ] ℝ).toLinearMap.smulRight (Finsupp.single 1 1)

def linkB (k : Fin 3) : (Fin 2 →₀ ℝ) →ₗ[ℝ] E3 :=
  (Finsupp.lapply 0).smulRight (e (k + 1)) + (Finsupp.lapply 1).smulRight (e (k + 2))

lemma linkA_apply (k : Fin 3) (p : E3) (i : Fin 2) :
    linkA k p i = if i = 0 then p (k + 1) else p (k + 2) := by
  fin_cases i <;> simp [linkA]

lemma linkB_apply (k : Fin 3) (y : Fin 2 →₀ ℝ) (i : Fin 3) :
    linkB k y i = y 0 * e (k + 1) i + y 1 * e (k + 2) i := by
  simp [linkB]

def linkEquiv (k : Fin 3) : PLEquiv (tri.link {e k}) (stdSimplex 1) where
  toFun p := ⟨linkA k p, by
    obtain ⟨h0, h1, hk⟩ := mem_tri_link_space.1 p.2
    refine mem_stdSimplex_one_space.2 ⟨fun i => ?_, ?_⟩
    · rw [linkA_apply]; split_ifs <;> exact h0 _
    · rw [Fin.sum_univ_two, linkA_apply, linkA_apply, sum_three _ k] at *
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq] at *
      linarith⟩
  invFun y := ⟨linkB k y, by
    obtain ⟨h0, h1⟩ := mem_stdSimplex_one_space.1 y.2
    rw [Fin.sum_univ_two] at h1
    have := h0 0; have := h0 1
    refine mem_tri_link_space.2 ⟨fun i => ?_, ?_, ?_⟩
    · rw [linkB_apply, e_apply, e_apply]; split_ifs <;> simp <;> positivity
    · simp only [linkB_apply, e_apply]
      fin_cases k <;> simp [Fin.sum_univ_three] <;> linarith
    · simp only [linkB_apply, e_apply]
      fin_cases k <;> simp⟩
  left_inv p := by
    obtain ⟨h0, h1, hk⟩ := mem_tri_link_space.1 p.2
    apply Subtype.ext
    ext i
    show linkB k (linkA k (p : E3)) i = (p : E3) i
    simp only [linkB_apply, linkA_apply, e_apply]
    fin_cases k <;> fin_cases i <;> simp_all
  right_inv y := by
    apply Subtype.ext
    ext i
    show linkA k (linkB k (y : Fin 2 →₀ ℝ)) i = (y : Fin 2 →₀ ℝ) i
    fin_cases k <;> fin_cases i <;> simp [linkA_apply, linkB_apply, e_apply]
  isPLMap_toFun := ⟨tri_faces_finite.subset fun _ h => h.1, tri.link {e k},
    tri_faces_finite.subset fun _ h => h.1, rfl,
    fun _ _ => ⟨(linkA k).toAffineMap, fun _ _ => rfl⟩⟩
  isPLMap_invFun := ⟨stdSimplex_one_faces_finite, stdSimplex 1, stdSimplex_one_faces_finite, rfl,
    fun _ _ => ⟨(linkB k).toAffineMap, fun _ _ => rfl⟩⟩

lemma tri_isCombinatorialManifoldWithBoundary : tri.IsCombinatorialManifoldWithBoundary 2 := by
  refine ⟨tri_faces_finite, fun v hv => ?_⟩
  obtain ⟨u, -, hu⟩ := (hv : {v} ∈ tri.faces)
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (hu ▸ Finset.mem_singleton_self v)
  subst hk
  exact Or.inr ⟨linkEquiv k⟩

lemma image_eq_of_isOrderedFace {f : Fin 3 → E3} (hf : tri.IsOrderedFace f) :
    Finset.univ.image f = Finset.univ.image e := by
  obtain ⟨u, -, hu⟩ := hf.2
  have hc : u.card = 3 := by
    rw [← card_image_e, ← hu, Finset.card_image_of_injective _ hf.1, Finset.card_univ,
      Fintype.card_fin]
  rw [hu, Finset.eq_univ_of_card u (by simpa using hc)]

lemma exists_perm_of_isOrderedFace {f : Fin 3 → E3} (hf : tri.IsOrderedFace f) :
    ∃ π : Equiv.Perm (Fin 3), ∀ i, f i = e (π i) := by
  have h : ∀ i, ∃ k, e k = f i := fun i => by
    have : f i ∈ Finset.univ.image e := image_eq_of_isOrderedFace hf ▸
      Finset.mem_image_of_mem f (Finset.mem_univ i)
    simpa using this
  choose π₀ hπ₀ using h
  have hinj : Function.Injective π₀ := fun i j hij => hf.1 (by rw [← hπ₀, ← hπ₀, hij])
  exact ⟨Equiv.ofBijective π₀ (Finite.injective_iff_bijective.1 hinj), fun i => (hπ₀ i).symm⟩

lemma det_perm (π : Equiv.Perm (Fin 3)) :
    Matrix.det (Matrix.of fun i j => e (π j) i) = ((Equiv.Perm.sign π : ℤ) : ℝ) := by
  have : (Matrix.of fun i j => e (π j) i) = Equiv.Perm.permMatrix ℝ π.symm := by
    ext i j
    simp only [Matrix.of_apply, e_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq]
    by_cases h : i = π j
    · rw [if_pos h, if_pos (by rw [h, Equiv.symm_apply_apply])]
    · rw [if_neg h, if_neg (fun h' => h (by rw [← h', Equiv.apply_symm_apply]))]
  rw [this, Matrix.det_permutation, Equiv.Perm.sign_symm]

open scoped Classical in
def orient : tri.Orientation 2 where
  toFun f := if tri.IsOrderedFace f then
    ((SignType.sign (Matrix.det (Matrix.of fun i j => f j i)) : SignType) : ℤ) else 0
  toFun_eq_zero f hf := if_neg hf
  toFun_eq_one_or f hf := by
    rw [if_pos hf]
    obtain ⟨π, hπ⟩ := exists_perm_of_isOrderedFace hf
    have : (Matrix.of fun i j => f j i) = Matrix.of fun i j => e (π j) i := by
      ext i j; simp [hπ]
    rw [this, det_perm]
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  toFun_comp_perm f σ := by
    have himg : Finset.univ.image (f ∘ σ) = Finset.univ.image f := by
      rw [← Finset.image_image, Finset.image_univ_equiv]
    have hiff : tri.IsOrderedFace (f ∘ σ) ↔ tri.IsOrderedFace f := by
      unfold IsOrderedFace
      rw [himg, Equiv.injective_comp]
    by_cases hf : tri.IsOrderedFace f
    · rw [if_pos (hiff.2 hf), if_pos hf]
      have : (Matrix.of fun i j => (f ∘ σ) j i) = (Matrix.of fun i j => f j i).submatrix id σ := by
        ext i j; rfl
      rw [this, Matrix.det_permute']
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, Left.sign_neg]
    · rw [if_neg (mt hiff.1 hf), if_neg hf, mul_zero]
  opposite a b g hab _ ha hb := by
    exfalso
    have hmem : a ∈ Finset.univ.image (Fin.cons b g : Fin (2 + 1) → E3) := by
      rw [image_eq_of_isOrderedFace hb, ← image_eq_of_isOrderedFace ha]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
    induction i using Fin.cases with
    | zero => exact hab (by simpa using hi.symm)
    | succ j =>
      have := ha.1 (a₁ := Fin.succ j) (a₂ := 0) (by simpa using hi)
      exact Fin.succ_ne_zero j this

lemma orient_cyclic (j : Fin 3) : orient.toFun ![e (j + 2), e j, e (j + 1)] = 1 := by
  have hf : tri.IsOrderedFace ![e (j + 2), e j, e (j + 1)] := by
    refine ⟨?_, ⟨Finset.univ, Finset.univ_nonempty, ?_⟩⟩
    · intro a b hab
      fin_cases j <;> fin_cases a <;> fin_cases b <;>
        first | rfl | exact absurd (e_injective hab) (by decide)
    · ext x; fin_cases j <;> simp [Fin.exists_fin_succ] <;> tauto
  simp only [orient, if_pos hf]
  fin_cases j <;> simp [Matrix.det_fin_three, e_apply]

def disk : OrientedPLManifold 2 tri.space where
  N := 3
  complex := tri
  isCombinatorialManifoldWithBoundary := tri_isCombinatorialManifoldWithBoundary
  homeo := Homeomorph.refl _
  orientation := orient

def orderedTriangle : OrderedSimplicialComplex (Fin 3) :=
  SimplicialManifold.Sanity.stdSimplex 2

abbrev v (k : Fin 3) : Fin 3 →₀ ℝ := Finsupp.single k 1

lemma v_apply (k j : Fin 3) : v k j = if j = k then 1 else 0 := by
  simp [v, Finsupp.single_apply, eq_comm]

lemma v_injective : Function.Injective v := fun _ _ h =>
  Finsupp.single_left_injective one_ne_zero h

def linkA' (k : Fin 3) : (Fin 3 →₀ ℝ) →ₗ[ℝ] (Fin 2 →₀ ℝ) :=
  (Finsupp.lapply (k + 1)).smulRight (Finsupp.single 0 1) +
    (Finsupp.lapply (k + 2)).smulRight (Finsupp.single 1 1)

def linkB' (k : Fin 3) : (Fin 2 →₀ ℝ) →ₗ[ℝ] (Fin 3 →₀ ℝ) :=
  (Finsupp.lapply 0).smulRight (v (k + 1)) + (Finsupp.lapply 1).smulRight (v (k + 2))

lemma linkA'_apply (k : Fin 3) (p : Fin 3 →₀ ℝ) (i : Fin 2) :
    linkA' k p i = if i = 0 then p (k + 1) else p (k + 2) := by
  fin_cases i <;> simp [linkA']

lemma linkB'_apply (k : Fin 3) (y : Fin 2 →₀ ℝ) (i : Fin 3) :
    linkB' k y i = y 0 * v (k + 1) i + y 1 * v (k + 2) i := by
  simp [linkB', v, Finsupp.single_apply]

section Std

abbrev decE : DecidableEq (Fin 3 →₀ ℝ) := fun a b =>
  @Finsupp.instDecidableEq (Fin 3) ℝ _ (fun a b => Classical.propDecidable (a = b))
    Real.decidableEq a b

attribute [local instance high] decE

abbrev K3 : SimplicialComplex ℝ (Fin 3 →₀ ℝ) :=
  @onFinsupp ℝ (Fin 3) (fun a b => Classical.propDecidable (a = b)) Real.decidableEq _ _ _
    (⊤ : PreAbstractSimplicialComplex (Fin 3))

lemma mem_K3_faces {s : Finset (Fin 3 →₀ ℝ)} :
    s ∈ K3.faces ↔ ∃ u : Finset (Fin 3), u.Nonempty ∧ s = u.image v := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, rfl⟩

lemma K3_faces_finite : K3.faces.Finite :=
  (Set.finite_univ.image fun u : Finset (Fin 3) => u.image v).subset fun _ h => by
    obtain ⟨u, -, hu⟩ := mem_K3_faces.1 h
    exact ⟨u, trivial, hu.symm⟩

lemma card_image_v (u : Finset (Fin 3)) : (u.image v).card = u.card :=
  Finset.card_image_of_injective u v_injective

lemma K3_link_space (k : Fin 3) :
    (K3.link {v k}).space = {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ x k = 0} := by
  ext p
  simp only [space, mem_iUnion, exists_prop, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨hu, hdis, -⟩, hp⟩
    obtain ⟨u, -, rfl⟩ := mem_K3_faces.1 hu
    obtain ⟨h0, hz, h1⟩ := (mem_hull_single u p).1 hp
    refine ⟨h0, h1, hz k fun hk => ?_⟩
    exact Finset.disjoint_singleton_left.1 hdis (Finset.mem_image_of_mem v hk)
  · rintro ⟨h0, h1, hk⟩
    have hne : (Finset.univ.erase k).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ k)]; simp
    refine ⟨(Finset.univ.erase k).image v, ⟨mem_K3_faces.2 ⟨_, hne, rfl⟩, ?_, ?_⟩,
      (mem_hull_single _ p).2 ⟨h0, fun i hi => ?_, h1⟩⟩
    · rw [Finset.disjoint_singleton_left]
      intro h
      obtain ⟨j, hj, hje⟩ := Finset.mem_image.1 h
      exact (Finset.mem_erase.1 hj).1 (v_injective hje)
    · refine mem_K3_faces.2 ⟨insert k (Finset.univ.erase k), Finset.insert_nonempty _ _, ?_⟩
      rw [Finset.image_insert, Finset.insert_eq]
    · simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, not_not] at hi
      exact hi ▸ hk

lemma mem_K3_link_space {k : Fin 3} {p : Fin 3 →₀ ℝ} :
    p ∈ (K3.link {v k}).space ↔ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ p k = 0 := by
  rw [K3_link_space]; rfl

def linkEquiv' (k : Fin 3) : PLEquiv (K3.link {v k}) (stdSimplex 1) where
  toFun p := ⟨linkA' k p, by
    obtain ⟨h0, h1, hk⟩ := mem_K3_link_space.1 p.2
    refine mem_stdSimplex_one_space.2 ⟨fun i => ?_, ?_⟩
    · rw [linkA'_apply]; split_ifs <;> exact h0 _
    · rw [Fin.sum_univ_two, linkA'_apply, linkA'_apply, sum_three _ k] at *
      simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq] at *
      linarith⟩
  invFun y := ⟨linkB' k y, by
    obtain ⟨h0, h1⟩ := mem_stdSimplex_one_space.1 y.2
    rw [Fin.sum_univ_two] at h1
    have := h0 0; have := h0 1
    refine mem_K3_link_space.2 ⟨fun i => ?_, ?_, ?_⟩
    · rw [linkB'_apply, v_apply, v_apply]; split_ifs <;> simp <;> positivity
    · simp only [linkB'_apply, v_apply]
      fin_cases k <;> simp [Fin.sum_univ_three] <;> linarith
    · simp only [linkB'_apply, v_apply]
      fin_cases k <;> simp⟩
  left_inv p := by
    have hp := mem_K3_link_space.1 p.2
    obtain ⟨h0, h1, hk⟩ := hp
    apply Subtype.ext
    ext i
    show linkB' k (linkA' k (p : Fin 3 →₀ ℝ)) i = (p : Fin 3 →₀ ℝ) i
    simp only [linkB'_apply, linkA'_apply, v_apply]
    fin_cases k <;> fin_cases i <;> simp_all
  right_inv y := by
    apply Subtype.ext
    ext i
    show linkA' k (linkB' k (y : Fin 2 →₀ ℝ)) i = (y : Fin 2 →₀ ℝ) i
    fin_cases k <;> fin_cases i <;> simp [linkA'_apply, linkB'_apply]
  isPLMap_toFun := ⟨K3_faces_finite.subset fun _ h => h.1, K3.link {v k},
    K3_faces_finite.subset fun _ h => h.1, rfl,
    fun _ _ => ⟨(linkA' k).toAffineMap, fun _ _ => rfl⟩⟩
  isPLMap_invFun := ⟨stdSimplex_one_faces_finite, stdSimplex 1, stdSimplex_one_faces_finite, rfl,
    fun _ _ => ⟨(linkB' k).toAffineMap, fun _ _ => rfl⟩⟩

lemma K3_isCombinatorialManifoldWithBoundary : K3.IsCombinatorialManifoldWithBoundary 2 := by
  refine ⟨K3_faces_finite, fun w hw => ?_⟩
  obtain ⟨u, -, hu⟩ := mem_K3_faces.1 (hw : {w} ∈ K3.faces)
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (hu ▸ Finset.mem_singleton_self w)
  subst hk
  exact Or.inr ⟨linkEquiv' k⟩

lemma image_eq_of_isOrderedFace' {f : Fin 3 → Fin 3 →₀ ℝ} (hf : K3.IsOrderedFace f) :
    Finset.univ.image f = Finset.univ.image v := by
  obtain ⟨u, -, hu⟩ := mem_K3_faces.1 hf.2
  have hc : u.card = 3 := by
    rw [← card_image_v, ← hu, Finset.card_image_of_injective _ hf.1, Finset.card_univ,
      Fintype.card_fin]
  rw [hu, Finset.eq_univ_of_card u (by simpa using hc)]

lemma exists_perm_of_isOrderedFace' {f : Fin 3 → Fin 3 →₀ ℝ} (hf : K3.IsOrderedFace f) :
    ∃ π : Equiv.Perm (Fin 3), ∀ i, f i = v (π i) := by
  have h : ∀ i, ∃ k, v k = f i := fun i => by
    have : f i ∈ Finset.univ.image v := image_eq_of_isOrderedFace' hf ▸
      Finset.mem_image_of_mem f (Finset.mem_univ i)
    simpa using this
  choose π₀ hπ₀ using h
  have hinj : Function.Injective π₀ := fun i j hij => hf.1 (by rw [← hπ₀, ← hπ₀, hij])
  exact ⟨Equiv.ofBijective π₀ (Finite.injective_iff_bijective.1 hinj), fun i => (hπ₀ i).symm⟩

lemma det_perm' (π : Equiv.Perm (Fin 3)) :
    Matrix.det (Matrix.of fun i j => v (π j) i) = ((Equiv.Perm.sign π : ℤ) : ℝ) := by
  have : (Matrix.of fun i j => v (π j) i) = Equiv.Perm.permMatrix ℝ π.symm := by
    ext i j
    simp only [Matrix.of_apply, v_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
      Option.mem_def, Option.some.injEq]
    by_cases h : i = π j
    · rw [if_pos h, if_pos (by rw [h, Equiv.symm_apply_apply])]
    · rw [if_neg h, if_neg (fun h' => h (by rw [← h', Equiv.apply_symm_apply]))]
  rw [this, Matrix.det_permutation, Equiv.Perm.sign_symm]

open scoped Classical in
def orientStd : K3.Orientation 2 where
  toFun f := if K3.IsOrderedFace f then
    ((SignType.sign (Matrix.det (Matrix.of fun i j => f j i)) : SignType) : ℤ) else 0
  toFun_eq_zero f hf := if_neg hf
  toFun_eq_one_or f hf := by
    rw [if_pos hf]
    obtain ⟨π, hπ⟩ := exists_perm_of_isOrderedFace' hf
    have : (Matrix.of fun i j => f j i) = Matrix.of fun i j => v (π j) i := by
      ext i j; simp [hπ]
    rw [this, det_perm']
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  toFun_comp_perm f σ := by
    have himg : Finset.univ.image (f ∘ σ) = Finset.univ.image f := by
      rw [← Finset.image_image, Finset.image_univ_equiv]
    have hiff : K3.IsOrderedFace (f ∘ σ) ↔ K3.IsOrderedFace f := by
      unfold IsOrderedFace
      rw [himg, Equiv.injective_comp]
    by_cases hf : K3.IsOrderedFace f
    · rw [if_pos (hiff.2 hf), if_pos hf]
      have : (Matrix.of fun i j => (f ∘ σ) j i) = (Matrix.of fun i j => f j i).submatrix id σ := by
        ext i j; rfl
      rw [this, Matrix.det_permute']
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, Left.sign_neg]
    · rw [if_neg (mt hiff.1 hf), if_neg hf, mul_zero]
  opposite a b g hab _ ha hb := by
    exfalso
    have hmem : a ∈ Finset.univ.image (Fin.cons b g : Fin (2 + 1) → Fin 3 →₀ ℝ) := by
      rw [image_eq_of_isOrderedFace' hb, ← image_eq_of_isOrderedFace' ha]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hmem
    induction i using Fin.cases with
    | zero => exact hab (by simpa using hi.symm)
    | succ j =>
      have := ha.1 (a₁ := Fin.succ j) (a₂ := 0) (by simpa using hi)
      exact Fin.succ_ne_zero j this

end Std

open scoped Classical in
def triangle : SimplicialManifold (Fin 3) 2 :=
  { orderedTriangle with
    isCombinatorialManifoldWithBoundary := K3_isCombinatorialManifoldWithBoundary
    orientation := orientStd }

theorem univ_mem_triangle_faces : (Finset.univ : Finset (Fin 3)) ∈ triangle.faces :=
  Finset.univ_nonempty

end QT.Witnesses.Topology.PiecewiseLinear.SimplicialManifold

namespace SimplicialManifold.BoundarySanity

open Geometry Geometry.SimplicialComplex

noncomputable section

/-- The standard realisation of an abstract complex does not depend on the way in which equality
of vertices is decided. -/
theorem onFinsupp_congr {ι : Type*} (d d' : DecidableEq ι) (P : PreAbstractSimplicialComplex ι) :
    @onFinsupp ℝ ι d _ _ _ _ P = @onFinsupp ℝ ι d' _ _ _ _ P := by
  cases Subsingleton.elim d d'
  rfl

/-- An orientation, read for another way of deciding equality of the points and for an equal
complex. -/
def copyOrientation {E : Type*} [AddCommGroup E] [Module ℝ E] {d d' : DecidableEq E}
    {K K' : SimplicialComplex ℝ E} {n : ℕ} (ω : @Orientation E _ _ d K n) (h : K = K') :
    @Orientation E _ _ d' K' n := by
  subst h
  cases Subsingleton.elim d d'
  exact ω

/-- Reading an orientation for another way of deciding equality does not change its signs. -/
theorem copyOrientation_toFun {E : Type*} [AddCommGroup E] [Module ℝ E] {d d' : DecidableEq E}
    {K K' : SimplicialComplex ℝ E} {n : ℕ} (ω : @Orientation E _ _ d K n) (h : K = K') :
    @Orientation.toFun E _ _ d' K' n (copyOrientation ω h) = @Orientation.toFun E _ _ d K n ω := by
  subst h
  cases Subsingleton.elim d d'
  rfl

/-- A closed combinatorial manifold is a combinatorial manifold with (empty) boundary, for any
way of deciding equality of the points. -/
theorem isCombinatorialManifoldWithBoundary_of_closed {E : Type*} [AddCommGroup E] [Module ℝ E]
    {d d' : DecidableEq E} {K K' : SimplicialComplex ℝ E} {n : ℕ}
    (hK : @IsCombinatorialManifold E _ _ d K n) (h : K = K') :
    @IsCombinatorialManifoldWithBoundary E _ _ d' K' n := by
  subst h
  cases Subsingleton.elim d d'
  refine ⟨hK.1, fun v hv => ?_⟩
  have := hK.2 v hv
  cases n with
  | zero => exact this
  | succ m => exact Or.inl this

/-- The ordered complex of the boundary of the `(n + 2)`-simplex with the vertices
`0 < 1 < ⋯ < n + 2`: its simplices are the nonempty proper sets of vertices, each with the order
of the indices. -/
def simplexBoundaryOrdered (n : ℕ) : OrderedSimplicialComplex (Fin (n + 2 + 1)) where
  faces := {s | s.Nonempty ∧ s ≠ Finset.univ}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, by rintro rfl; exact hs.2 (Finset.univ_subset_iff.1 hts)⟩⟩
  lt v w := v < w
  exists_mem_of_lt {v w} _ := ⟨{v, w}, ⟨Finset.insert_nonempty _ _, fun h => by
    have hc := congrArg Finset.card h
    rw [Finset.card_univ, Fintype.card_fin] at hc
    have := Finset.card_le_two (a := v) (b := w)
    omega⟩, by simp, by simp⟩
  irrefl := lt_irrefl
  trans := by intros; apply lt_trans <;> assumption
  total _ _ _ _ _ _ h := lt_or_gt_of_ne h

open scoped Classical in
/-- An ordered complex whose standard realisation is a closed combinatorial `n`-manifold with an
orientation is a simplicial `n`-manifold. -/
def ofRealisation {ι : Type*} {n : ℕ} (K : OrderedSimplicialComplex ι)
    {d : DecidableEq (ι →₀ ℝ)} {L : SimplicialComplex ℝ (ι →₀ ℝ)}
    (hL : SimplicialComplex.onFinsupp (𝕜 := ℝ) K.toPreAbstractSimplicialComplex = L)
    (hm : @IsCombinatorialManifold _ _ _ d L n) (ω : @Orientation _ _ _ d L n) :
    SimplicialManifold ι n :=
  { K with
    isCombinatorialManifoldWithBoundary := isCombinatorialManifoldWithBoundary_of_closed hm hL.symm
    orientation := copyOrientation ω hL.symm }

open scoped Classical in
/-- The sign that the orientation of a simplicial manifold gives to a list of vertices. -/
def listSign {ι : Type*} {n : ℕ} (X : SimplicialManifold ι n) (f : Fin (n + 1) → ι) : ℤ :=
  X.orientation.toFun fun i => Finsupp.single (f i) (1 : ℝ)

/-- The simplicial manifold of a realisation has the signs of the given orientation. -/
theorem listSign_ofRealisation {ι : Type*} {n : ℕ} (K : OrderedSimplicialComplex ι)
    {d : DecidableEq (ι →₀ ℝ)} {L : SimplicialComplex ℝ (ι →₀ ℝ)}
    (hL : @SimplicialComplex.onFinsupp ℝ ι (Classical.decEq ι) _ _ _ _
      K.toPreAbstractSimplicialComplex = L)
    (hm : @IsCombinatorialManifold _ _ _ d L n) (ω : @Orientation _ _ _ d L n)
    (f : Fin (n + 1) → ι) :
    listSign (ofRealisation K hL hm ω) f =
      @Orientation.toFun _ _ _ d L n ω fun i => Finsupp.single (f i) (1 : ℝ) :=
  congrFun (copyOrientation_toFun _ _) _

/-- The sign of a top-dimensional simplex is the sign that the orientation gives to the
increasing list of its vertices. -/
theorem simplexSign_eq_listSign {ι : Type*} {n : ℕ} (X : SimplicialManifold ι n) {σ : Finset ι}
    (hσ : σ ∈ X.faces) (f : Fin (n + 1) → ι) (hf : Function.Injective f)
    (himg : Set.range f = σ) (hlt : ∀ i j, i < j → X.lt (f i) (f j)) :
    (X.simplexSign σ : ℤ) = listSign X f := by
  classical
  refine Sanity.simplexSign_eq_toFun X hσ f hf ?_ hlt
  apply Finset.coe_injective
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, himg]

/-- The standard realisation of the ordered complex of the boundary of the simplex is the
boundary of the standard simplex. -/
theorem onFinsupp_simplexBoundaryOrdered (n : ℕ) :
    @SimplicialComplex.onFinsupp ℝ (Fin (n + 2 + 1)) (Classical.decEq _) _ _ _ _
      (simplexBoundaryOrdered n).toPreAbstractSimplicialComplex = stdSimplexBoundary (n + 2) :=
  onFinsupp_congr _ _ _

/-- The boundary of the `(n + 2)`-simplex `+(0 1 … n + 2)` as a closed oriented simplicial
`(n + 1)`-manifold: the complex of the nonempty proper sets of vertices, each ordered by the
indices, with the orientation induced from the simplex. For `n = 1` this is `∂Δ³`, the boundary
of `+(0123)`, a simplicial `2`-sphere. -/
def simplexBoundary (n : ℕ) : SimplicialManifold (Fin (n + 2 + 1)) (n + 1) :=
  ofRealisation (simplexBoundaryOrdered n) (onFinsupp_simplexBoundaryOrdered n)
    (stdSimplexBoundary.isCombinatorialManifold n) (stdSimplexBoundary.orientation (n + 1))

/-- The simplices of the boundary of the simplex are the nonempty proper sets of vertices. -/
theorem mem_faces_simplexBoundary {n : ℕ} {s : Finset (Fin (n + 2 + 1))} :
    s ∈ (simplexBoundary n).faces ↔ s.Nonempty ∧ s ≠ Finset.univ :=
  Iff.rfl

/-- The order of the vertices of the boundary of the simplex is the order of the indices. -/
theorem lt_simplexBoundary {n : ℕ} {v w : Fin (n + 2 + 1)} : (simplexBoundary n).lt v w ↔ v < w :=
  Iff.rfl

/-- The orientation of the boundary of the simplex takes the values of the boundary
orientation of the standard realisation. -/
theorem listSign_simplexBoundary (n : ℕ) (f : Fin (n + 2) → Fin (n + 2 + 1)) :
    listSign (simplexBoundary n) f =
      (stdSimplexBoundary.orientation (n + 1)).toFun fun i => Finsupp.single (f i) (1 : ℝ) :=
  listSign_ofRealisation _ _ _ _ f

/-- The face opposite to a vertex is a simplex of the boundary of the simplex. -/
theorem compl_singleton_mem_faces_simplexBoundary {n : ℕ} (k : Fin (n + 2 + 1)) :
    ({k}ᶜ : Finset (Fin (n + 2 + 1))) ∈ (simplexBoundary n).faces := by
  rw [mem_faces_simplexBoundary]
  refine ⟨⟨k + 1, ?_⟩, fun h => ?_⟩
  · rw [Finset.mem_compl, Finset.mem_singleton]
    exact add_eq_left.not.2 (by simp)
  · have := Finset.mem_univ k
    rw [← h] at this
    simp at this

/-- In the boundary of the simplex `+(0 1 … n + 2)` the face opposite to the vertex `k` carries
the sign `(-1) ^ k`: the signs of the boundary formula `∂(0 1 … n + 2) = ∑ (-1) ^ k (0 … k̂ …)`. -/
theorem simplexSign_simplexBoundary (n : ℕ) (k : Fin (n + 2 + 1)) :
    ((simplexBoundary n).simplexSign {k}ᶜ : ℤ) = (-1) ^ (k : ℕ) := by
  rw [simplexSign_eq_listSign (simplexBoundary n) (compl_singleton_mem_faces_simplexBoundary k)
    k.succAbove Fin.succAbove_right_injective (by simp [Fin.range_succAbove])
    (fun i j h => lt_simplexBoundary.2 (Fin.strictMono_succAbove k h)),
    listSign_simplexBoundary]
  exact stdSimplexBoundary.orientation_toFun_succAbove k

/-- The signs of the four triangles of `∂Δ³`, the boundary of `+(0123)`, a closed oriented
simplicial `2`-sphere: `+(123)`, `-(023)`, `+(013)`, `-(012)`. -/
theorem simplexSign_tetrahedronBoundary :
    (simplexBoundary 1).simplexSign {1, 2, 3} = 1 ∧ (simplexBoundary 1).simplexSign {0, 2, 3} = -1 ∧
      (simplexBoundary 1).simplexSign {0, 1, 3} = 1 ∧
      (simplexBoundary 1).simplexSign {0, 1, 2} = -1 := by
  have h := simplexSign_simplexBoundary 1
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  rw [show ({0}ᶜ : Finset (Fin 4)) = {1, 2, 3} by decide] at h0
  rw [show ({1}ᶜ : Finset (Fin 4)) = {0, 2, 3} by decide] at h1
  rw [show ({2}ᶜ : Finset (Fin 4)) = {0, 1, 3} by decide] at h2
  rw [show ({3}ᶜ : Finset (Fin 4)) = {0, 1, 2} by decide] at h3
  exact ⟨Units.ext (by simpa using h0), Units.ext (by simpa using h1),
    Units.ext (by simpa using h2), Units.ext (by simpa using h3)⟩

/-- The boundary of `+(0123)` exists as a closed oriented simplicial `2`-sphere: there is a
simplicial `2`-manifold whose simplices are the nonempty proper sets of the four vertices, ordered
by their indices, with the signs `+(123)`, `-(023)`, `+(013)`, `-(012)`. -/
theorem exists_simplicialManifold_tetrahedronBoundary :
    ∃ X : SimplicialManifold (Fin 4) 2, X.faces = {s | s.Nonempty ∧ s ≠ Finset.univ} ∧
      (∀ v w, X.lt v w ↔ v < w) ∧ X.simplexSign {1, 2, 3} = 1 ∧ X.simplexSign {0, 2, 3} = -1 ∧
      X.simplexSign {0, 1, 3} = 1 ∧ X.simplexSign {0, 1, 2} = -1 :=
  ⟨simplexBoundary 1, rfl, fun _ _ => Iff.rfl, simplexSign_tetrahedronBoundary⟩

/-- The boundary of the `4`-simplex `+(01234)` is a closed oriented simplicial manifold of
dimension three, the dimension of the source's standing convention: a simplicial `3`-sphere with
five tetrahedra, of which `(1234)` and `(0123)` are positive and `(0234)` is negative. -/
theorem simplexSign_fourSimplexBoundary :
    (simplexBoundary 2).simplexSign {1, 2, 3, 4} = 1 ∧
      (simplexBoundary 2).simplexSign {0, 2, 3, 4} = -1 ∧
      (simplexBoundary 2).simplexSign {0, 1, 2, 3} = 1 := by
  have h := simplexSign_simplexBoundary 2
  have h0 := h 0
  have h1 := h 1
  have h4 := h 4
  rw [show ({0}ᶜ : Finset (Fin 5)) = {1, 2, 3, 4} by decide] at h0
  rw [show ({1}ᶜ : Finset (Fin 5)) = {0, 2, 3, 4} by decide] at h1
  rw [show ({4}ᶜ : Finset (Fin 5)) = {0, 1, 2, 3} by decide] at h4
  exact ⟨Units.ext (by simpa using h0), Units.ext (by simpa using h1),
    Units.ext (by simpa using h4)⟩

/-- The signs of the orientation of a simplicial manifold, read on an equal complex. -/
theorem listSign_eq_copyOrientation_toFun {ι : Type*} {n : ℕ} (X : SimplicialManifold ι n)
    {d : DecidableEq (ι →₀ ℝ)} {L : SimplicialComplex ℝ (ι →₀ ℝ)}
    (hL : @SimplicialComplex.onFinsupp ℝ ι (Classical.decEq ι) _ _ _ _
      X.toPreAbstractSimplicialComplex = L) (f : Fin (n + 1) → ι) :
    listSign X f = @Orientation.toFun _ _ _ d L n (copyOrientation X.orientation hL)
      fun i => Finsupp.single (f i) (1 : ℝ) :=
  (congrFun (copyOrientation_toFun X.orientation hL) _).symm

/-- Coherence of the orientation: in every simplicial `(n + 1)`-manifold whose simplices are
the nonempty proper sets of the `n + 3` vertices, ordered by their indices, the signs of the
top-dimensional simplices alternate. The sign of the face opposite to the vertex `k` is
`(-1) ^ k` times the sign of the face opposite to the vertex `0`, so that the boundary of the
simplex carries exactly two orientations. -/
theorem simplexSign_eq_of_faces_eq (n : ℕ) (X : SimplicialManifold (Fin (n + 2 + 1)) (n + 1))
    (hfaces : X.faces = {s | s.Nonempty ∧ s ≠ Finset.univ}) (hlt : ∀ v w, X.lt v w ↔ v < w)
    (k : Fin (n + 2 + 1)) :
    (X.simplexSign {k}ᶜ : ℤ) = (-1) ^ (k : ℕ) * (X.simplexSign {0}ᶜ : ℤ) := by
  have hmem : ∀ j : Fin (n + 2 + 1), ({j}ᶜ : Finset (Fin (n + 2 + 1))) ∈ X.faces := fun j => by
    rw [hfaces]
    exact compl_singleton_mem_faces_simplexBoundary j
  have hpre : X.toPreAbstractSimplicialComplex =
      (simplexBoundaryOrdered n).toPreAbstractSimplicialComplex :=
    PreAbstractSimplicialComplex.ext hfaces
  have hK : @SimplicialComplex.onFinsupp ℝ (Fin (n + 2 + 1)) (Classical.decEq _) _ _ _ _
      X.toPreAbstractSimplicialComplex = stdSimplexBoundary (n + 2) := by
    rw [hpre]
    exact onFinsupp_simplexBoundaryOrdered n
  let ω : (stdSimplexBoundary (n + 2)).Orientation (n + 1) := copyOrientation X.orientation hK
  have hsign : ∀ j : Fin (n + 2 + 1), (X.simplexSign {j}ᶜ : ℤ) =
      ω.toFun fun i => Finsupp.single (j.succAbove i) (1 : ℝ) := fun j =>
    (simplexSign_eq_listSign X (hmem j) j.succAbove Fin.succAbove_right_injective
      (by simp [Fin.range_succAbove])
      (fun i i' h => (hlt _ _).2 (Fin.strictMono_succAbove j h))).trans
      (listSign_eq_copyOrientation_toFun X hK _)
  have h0 := hsign 0
  simp only [Fin.succAbove_zero] at h0
  rw [hsign k, h0, stdSimplexBoundary.toFun_succAbove]

/-- Coherence in dimension one: in every simplicial `1`-manifold on the boundary of the triangle
`(012)`, with the order of the indices, the edge `(02)` has the sign opposite to the sign of the
edges `(12)` and `(01)`. -/
theorem simplexSign_triangleBoundary (X : SimplicialManifold (Fin 3) 1)
    (hfaces : X.faces = {s | s.Nonempty ∧ s ≠ Finset.univ}) (hlt : ∀ v w, X.lt v w ↔ v < w) :
    X.simplexSign {0, 2} = -X.simplexSign {1, 2} ∧ X.simplexSign {0, 1} = X.simplexSign {1, 2} := by
  have h1 := simplexSign_eq_of_faces_eq 0 X hfaces hlt 1
  have h2 := simplexSign_eq_of_faces_eq 0 X hfaces hlt 2
  rw [show ({1}ᶜ : Finset (Fin 3)) = {0, 2} by decide,
    show ({0}ᶜ : Finset (Fin 3)) = {1, 2} by decide] at h1
  rw [show ({2}ᶜ : Finset (Fin 3)) = {0, 1} by decide,
    show ({0}ᶜ : Finset (Fin 3)) = {1, 2} by decide] at h2
  exact ⟨Units.ext (by simpa using h1), Units.ext (by simpa using h2)⟩

/-- The signs `+1` on all faces do not come from an orientation: no simplicial `2`-manifold on
the boundary of the tetrahedron `(0123)`, with the order of the indices, gives the sign `+1` to
both `(123)` and `(023)`. -/
theorem not_simplexSign_eq_one_tetrahedronBoundary :
    ¬∃ X : SimplicialManifold (Fin 4) 2, X.faces = {s | s.Nonempty ∧ s ≠ Finset.univ} ∧
      (∀ v w, X.lt v w ↔ v < w) ∧ X.simplexSign {1, 2, 3} = 1 ∧ X.simplexSign {0, 2, 3} = 1 := by
  rintro ⟨X, hfaces, hlt, h0, h1⟩
  have h := simplexSign_eq_of_faces_eq 1 X hfaces hlt 1
  rw [show ({1}ᶜ : Finset (Fin 4)) = {0, 2, 3} by decide,
    show ({0}ᶜ : Finset (Fin 4)) = {1, 2, 3} by decide, h0, h1] at h
  norm_num at h

/-- The identity of the standard simplex is a simplicial map: it keeps the order of every pair
of vertices. -/
theorem isSimplicialMap_id (n : ℕ) :
    (Sanity.stdSimplex n).IsSimplicialMap (Sanity.stdSimplex n) id :=
  ⟨fun s hs => by rw [Finset.image_id]; exact hs, fun _ _ h => Or.inr h⟩

/-- The inclusion of the face opposite to the last vertex is a simplicial map from the standard
`n`-simplex to the standard `(n + 1)`-simplex. -/
theorem isSimplicialMap_castSucc (n : ℕ) :
    (Sanity.stdSimplex n).IsSimplicialMap (Sanity.stdSimplex (n + 1)) Fin.castSucc :=
  ⟨fun _ hs => hs.image _, fun _ _ h => Or.inr (Fin.castSucc_lt_castSucc_iff.2 h)⟩

/-- A monotone collapse: the map of the triangle `(012)` onto the edge `(01)` with `0 ↦ 0` and
`1, 2 ↦ 1` is simplicial.  It identifies the vertices `1` and `2` and keeps the order of `0` and
`1`, so a simplicial map need neither be injective nor identify every ordered pair. -/
theorem isSimplicialMap_collapse :
    (Sanity.stdSimplex 2).IsSimplicialMap (Sanity.stdSimplex 1) ![0, 1, 1] ∧
      (![0, 1, 1] : Fin 3 → Fin 2) 1 = ![0, 1, 1] 2 ∧
      (Sanity.stdSimplex 1).lt ((![0, 1, 1] : Fin 3 → Fin 2) 0) (![0, 1, 1] 1) := by
  refine ⟨⟨fun _ hs => hs.image _, ?_⟩, rfl, ?_⟩
  · have key : ∀ v w : Fin 3, v < w →
        (![0, 1, 1] : Fin 3 → Fin 2) v = ![0, 1, 1] w ∨
          (![0, 1, 1] : Fin 3 → Fin 2) v < ![0, 1, 1] w := by decide
    exact key
  · show (![0, 1, 1] : Fin 3 → Fin 2) 0 < ![0, 1, 1] 1
    decide

/-- The order-reversing collapse of the triangle `(012)` onto the edge `(01)`, with `0 ↦ 1` and
`1, 2 ↦ 0`, maps simplices to simplices but is not simplicial. -/
theorem not_isSimplicialMap_collapse_rev :
    (Sanity.stdSimplex 2).IsCombinatorialMap (Sanity.stdSimplex 1).toPreAbstractSimplicialComplex
        ![1, 0, 0] ∧
      ¬(Sanity.stdSimplex 2).IsSimplicialMap (Sanity.stdSimplex 1) ![1, 0, 0] := by
  refine ⟨fun _ hs => hs.image _, fun h => ?_⟩
  rcases h.2 0 1 (show (0 : Fin 3) < 1 by decide) with h' | h'
  · exact absurd h' (by decide)
  · exact absurd (show (![1, 0, 0] : Fin 3 → Fin 2) 0 < ![1, 0, 0] 1 from h') (by decide)

end

end SimplicialManifold.BoundarySanity

namespace SimplicialManifold.OrderSanity


variable {ι : Type*}

/-- In an ordered complex two vertices are never compared both ways. -/
theorem lt_not_symm (K : OrderedSimplicialComplex ι) {v w : ι} (h : K.lt v w) : ¬K.lt w v := by
  intro h'
  obtain ⟨s, hs, hv, hw⟩ := K.exists_mem_of_lt h
  exact K.irrefl v (K.trans s hs v hv w hw v hv h h')

/-- The source's form gives the notion back.  Let every simplex `σ` of a complex `P` carry a
strict total order `ord σ` of its vertices, the order of a face being the restriction of the
order of the simplex.  Then exactly one ordered complex on `P` induces these orders. -/
theorem existsUnique_of_compatible_orders (P : PreAbstractSimplicialComplex ι)
    (ord : Finset ι → ι → ι → Prop)
    (hirr : ∀ σ ∈ P.faces, ∀ v ∈ σ, ¬ord σ v v)
    (htrans : ∀ σ ∈ P.faces, ∀ u ∈ σ, ∀ v ∈ σ, ∀ w ∈ σ, ord σ u v → ord σ v w → ord σ u w)
    (htot : ∀ σ ∈ P.faces, ∀ v ∈ σ, ∀ w ∈ σ, v ≠ w → ord σ v w ∨ ord σ w v)
    (hface : ∀ σ ∈ P.faces, ∀ τ ∈ P.faces, τ ⊆ σ → ∀ v ∈ τ, ∀ w ∈ τ, ord τ v w ↔ ord σ v w) :
    ∃! K : OrderedSimplicialComplex ι, K.toPreAbstractSimplicialComplex = P ∧
      ∀ σ ∈ P.faces, ∀ v ∈ σ, ∀ w ∈ σ, K.lt v w ↔ ord σ v w := by
  classical
  have hpair : ∀ σ ∈ P.faces, ∀ v ∈ σ, ∀ w ∈ σ, ({v, w} : Finset ι) ∈ P.faces :=
      fun σ hσ v hv w hw =>
    (P.isRelLowerSet_faces hσ).2 (by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hv
      · rwa [Finset.mem_singleton.1 hx]) (Finset.insert_nonempty _ _)
  have key : ∀ σ ∈ P.faces, ∀ v ∈ σ, ∀ w ∈ σ,
      (∃ τ ∈ P.faces, v ∈ τ ∧ w ∈ τ ∧ ord τ v w) ↔ ord σ v w := by
    intro σ hσ v hv w hw
    constructor
    · rintro ⟨τ, hτ, hvτ, hwτ, h⟩
      have h2 := hpair τ hτ v hvτ w hwτ
      have hsub : ∀ ρ : Finset ι, v ∈ ρ → w ∈ ρ → ({v, w} : Finset ι) ⊆ ρ := by
        intro ρ hv hw x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hv
        · rwa [Finset.mem_singleton.1 hx]
      have hvp : v ∈ ({v, w} : Finset ι) := Finset.mem_insert_self _ _
      have hwp : w ∈ ({v, w} : Finset ι) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact (hface σ hσ _ h2 (hsub σ hv hw) v hvp w hwp).1
        ((hface τ hτ _ h2 (hsub τ hvτ hwτ) v hvp w hwp).2 h)
    · exact fun h => ⟨σ, hσ, hv, hw, h⟩
  refine ⟨{ toPreAbstractSimplicialComplex := P
            lt := fun v w => ∃ τ ∈ P.faces, v ∈ τ ∧ w ∈ τ ∧ ord τ v w
            exists_mem_of_lt := fun {v w} ⟨τ, hτ, hv, hw, _⟩ => ⟨τ, hτ, hv, hw⟩
            irrefl := fun v ⟨τ, hτ, hv, _, h⟩ => hirr τ hτ v hv h
            trans := fun s hs u hu v hv w hw huv hvw =>
              (key s hs u hu w hw).2 (htrans s hs u hu v hv w hw ((key s hs u hu v hv).1 huv)
                ((key s hs v hv w hw).1 hvw))
            total := fun s hs v hv w hw hne =>
              (htot s hs v hv w hw hne).imp (key s hs v hv w hw).2 (key s hs w hw v hv).2 },
    ⟨rfl, key⟩, ?_⟩
  rintro ⟨P', lt', h1, h2, h3, h4⟩ ⟨rfl, hK⟩
  have : lt' = fun v w => ∃ τ ∈ P'.faces, v ∈ τ ∧ w ∈ τ ∧ ord τ v w := by
    funext v w
    refine propext ⟨fun h => ?_, ?_⟩
    · obtain ⟨s, hs, hv, hw⟩ := h1 h
      exact ⟨s, hs, hv, hw, (hK s hs v hv w hw).1 h⟩
    · rintro ⟨τ, hτ, hv, hw, h⟩
      exact (hK τ hτ v hv w hw).2 h
  subst this
  rfl

/-- Conversely the orders that an ordered complex gives to its simplices are strict total
orders, and the order of a face is the restriction of the order of the simplex: both compare
the vertices by the relation `lt`. -/
theorem lt_isStrictTotalOrder (K : OrderedSimplicialComplex ι) {σ : Finset ι} (hσ : σ ∈ K.faces) :
    IsStrictTotalOrder σ fun v w => K.lt v w where
  irrefl v := K.irrefl v
  trans u v w := K.trans σ hσ u u.2 v v.2 w w.2
  trichotomous v w h₁ h₂ := by
    by_contra hne
    exact (K.total σ hσ v v.2 w w.2 fun h => hne (Subtype.ext h)).elim h₁ h₂

/-- The two orders of an edge: an ordered complex on the full edge orders its two vertices one
way or the other, and in no third way. -/
theorem lt_edge :
    ∀ K : OrderedSimplicialComplex (Fin 2), K.faces = {s | s.Nonempty} →
      (∀ v w, K.lt v w ↔ v < w) ∨ (∀ v w, K.lt v w ↔ w < v) := by
  intro K hK
  have hface : (Finset.univ : Finset (Fin 2)) ∈ K.faces := by
    rw [hK]; exact Finset.univ_nonempty
  rcases K.total _ hface 0 (Finset.mem_univ _) 1 (Finset.mem_univ _) (by decide) with h | h
  · refine Or.inl fun v w => ?_
    have h' := lt_not_symm K h
    have i0 := K.irrefl 0
    have i1 := K.irrefl 1
    fin_cases v <;> fin_cases w <;> simp_all
  · refine Or.inr fun v w => ?_
    have h' := lt_not_symm K h
    have i0 := K.irrefl 0
    have i1 := K.irrefl 1
    fin_cases v <;> fin_cases w <;> simp_all

/-- No ordered complex on the full triangle is cyclic: the order of the triangle is
transitive. -/
theorem not_exists_cyclic_triangle :
    ¬∃ K : OrderedSimplicialComplex (Fin 3), K.faces = {s | s.Nonempty} ∧ ∀ i, K.lt i (i + 1) := by
  rintro ⟨K, hK, h⟩
  have hface : (Finset.univ : Finset (Fin 3)) ∈ K.faces := by
    rw [hK]; exact Finset.univ_nonempty
  have h02 := K.trans _ hface 0 (Finset.mem_univ _) 1 (Finset.mem_univ _) 2 (Finset.mem_univ _)
    (h 0) (h 1)
  exact lt_not_symm K h02 (h 2)

/-- Vertices that lie in no common simplex are not compared: on two points without an edge the
relation of an ordered complex is empty. -/
theorem not_lt_twoPoints :
    ∀ K : OrderedSimplicialComplex (Fin 2), K.faces = {s | s.card = 1} → ∀ v w, ¬K.lt v w := by
  intro K hK v w h
  obtain ⟨s, hs, hv, hw⟩ := K.exists_mem_of_lt h
  rw [hK] at hs
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hs
  rw [Finset.mem_singleton] at hv hw
  subst hv hw
  exact K.irrefl _ h

/-- The vertices of a simplex of an ordered complex are listed in increasing order in exactly
one way, as in the notation `(v₀ v₁ … vₙ)` for an ordered simplex. -/
theorem existsUnique_strictMono_enum (K : OrderedSimplicialComplex ι) {σ : Finset ι}
    (hσ : σ ∈ K.faces) :
    ∃! e : Fin σ.card → ι, (∀ i, e i ∈ σ) ∧ ∀ i j, i < j → K.lt (e i) (e j) := by
  classical
  have := lt_isStrictTotalOrder K hσ
  let _ : LinearOrder σ := linearOrderOfSTO fun v w : σ => K.lt v w
  have hlt : ∀ a b : σ, a < b ↔ K.lt a b := fun _ _ => Iff.rfl
  let f : Fin σ.card ≃o σ := Fintype.orderIsoFinOfCardEq σ (Fintype.card_coe σ)
  refine ⟨fun i => f i, ⟨fun i => (f i).2, fun i j hij => (hlt _ _).1 (f.strictMono hij)⟩, ?_⟩
  rintro e ⟨he, hmono⟩
  let g : Fin σ.card → σ := fun i => ⟨e i, he i⟩
  have hg : StrictMono g := fun i j hij => (hlt _ _).2 (hmono i j hij)
  have hsurj : Function.Surjective g :=
    (Fintype.bijective_iff_injective_and_card g).2
      ⟨hg.injective, by rw [Fintype.card_fin, Fintype.card_coe]⟩ |>.2
  have : g = f := (hg.range_inj f.strictMono).1
    (by rw [hsurj.range_eq, f.surjective.range_eq])
  funext i
  exact congrArg Subtype.val (congrFun this i)

end SimplicialManifold.OrderSanity
