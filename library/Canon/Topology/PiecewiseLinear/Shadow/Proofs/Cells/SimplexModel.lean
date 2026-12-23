/-
Simplices and their boundaries as models of balls and spheres.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.LinkInvariance
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Polyhedra
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Realised
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Transport
import Canon.Lemmas.SimplicialComplex.LinearBijOn
import Canon.Lemmas.SimplicialComplex.PLEquivComposition
import Canon.Lemmas.Topology.PiecewiseLinear.StandardSimplex

/-!
# Simplices as models

The faces of a simplex in a vector space and its proper faces form complexes.  A complex is a
combinatorial ball or sphere exactly when a piecewise-affine bijection carries its space onto the
space of such a complex of the right dimension.

## Main definitions and results

* `HandleCalculus.faceComplex`, `HandleCalculus.properFaceComplex`: the two complexes.
* `HandleCalculus.nonempty_plEquiv_of_bijOn`, `HandleCalculus.exists_bijOn_of_plEquiv`.
* `HandleCalculus.isCombinatorialBall_iff`, `HandleCalculus.isCombinatorialSphere_iff`.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends

namespace HandleCalculus

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

section Faces

variable [DecidableEq E]

/-- All faces of a simplex. -/
def faceComplex (s : Finset E) (hs : AffineIndependent ℝ ((↑) : s → E)) :
    SimplicialComplex ℝ E :=
  ofAffineIndependent
    { faces := {t | t.Nonempty ∧ t ⊆ s}
      isRelLowerSet_faces := fun _ ht ↦ ⟨ht.1, fun _ hu hne ↦ ⟨hne, hu.trans ht.2⟩⟩ }
    (hs.mono (iUnion₂_subset fun _ ht ↦ Finset.coe_subset.2 ht.2))

/-- The proper faces of a simplex. -/
def properFaceComplex (s : Finset E) (hs : AffineIndependent ℝ ((↑) : s → E)) :
    SimplicialComplex ℝ E :=
  ofAffineIndependent
    { faces := {t | t.Nonempty ∧ t ⊆ s ∧ t ≠ s}
      isRelLowerSet_faces := fun _ ht ↦ ⟨ht.1, fun _ hu hne ↦
        ⟨hne, hu.trans ht.2.1, fun he ↦ ht.2.2 (ht.2.1.antisymm (he ▸ hu))⟩⟩ }
    (hs.mono (iUnion₂_subset fun _ ht ↦ Finset.coe_subset.2 ht.2.1))

variable {s : Finset E} {hs : AffineIndependent ℝ ((↑) : s → E)}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] in
/-- A subset of a finite set has finitely many subsets. -/
theorem finite_setOf_subset (s : Finset E) : {t : Finset E | t ⊆ s}.Finite :=
  s.powerset.finite_toSet.subset fun _ ht ↦ Finset.mem_powerset.2 ht

/-- The complex of all faces is finite. -/
theorem finite_faceComplex : (faceComplex s hs).faces.Finite :=
  (finite_setOf_subset s).subset fun _ ht ↦ ht.2

/-- The complex of proper faces is finite. -/
theorem finite_properFaceComplex : (properFaceComplex s hs).faces.Finite :=
  (finite_setOf_subset s).subset fun _ ht ↦ ht.2.1

/-- The space of all faces is the simplex. -/
theorem space_faceComplex : (faceComplex s hs).space = convexHull ℝ (s : Set E) := by
  ext x
  rw [mem_space_iff]
  refine ⟨fun ⟨t, ht, hx⟩ ↦ convexHull_mono (Finset.coe_subset.2 ht.2) hx, fun hx ↦
    ⟨s, ⟨Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, hx⟩), subset_rfl⟩, hx⟩⟩

/-- The space of the proper faces lies in the simplex. -/
theorem space_properFaceComplex_subset :
    (properFaceComplex s hs).space ⊆ convexHull ℝ (s : Set E) := fun x hx ↦ by
  obtain ⟨t, ht, hxt⟩ := mem_space_iff.1 hx
  exact convexHull_mono (Finset.coe_subset.2 ht.2.1) hxt

/-- The space of the proper faces consists of the points of the simplex in a face without some
vertex. -/
theorem mem_space_properFaceComplex {x : E} :
    x ∈ (properFaceComplex s hs).space ↔
      ∃ v ∈ s, x ∈ convexHull ℝ ((s.erase v : Finset E) : Set E) := by
  rw [mem_space_iff]
  constructor
  · rintro ⟨t, ⟨-, hts, hne⟩, hx⟩
    obtain ⟨v, hv, hvt⟩ := Finset.exists_of_ssubset ⟨hts, fun h ↦ hne (hts.antisymm h)⟩
    exact ⟨v, hv, convexHull_mono (Finset.coe_subset.2 fun u hu ↦
      Finset.mem_erase.2 ⟨ne_of_mem_of_not_mem hu hvt, hts hu⟩) hx⟩
  · rintro ⟨v, hv, hx⟩
    exact ⟨s.erase v, ⟨Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, hx⟩),
      Finset.erase_subset v s, fun h ↦ (h ▸ Finset.notMem_erase v s) hv⟩, hx⟩

/-- The link of a vertex in the complex of all faces. -/
theorem link_faceComplex {v : E} (hv : v ∈ s) :
    (faceComplex s hs).link {v} =
      faceComplex (s.erase v) (hs.mono (Finset.coe_subset.2 (Finset.erase_subset v s))) := by
  refine SimplicialComplex.ext (Set.ext fun t ↦ ?_)
  show (t.Nonempty ∧ t ⊆ s) ∧ Disjoint {v} t ∧ ({v} ∪ t).Nonempty ∧ {v} ∪ t ⊆ s ↔
    t.Nonempty ∧ t ⊆ s.erase v
  rw [Finset.disjoint_singleton_left, Finset.subset_erase, Finset.union_subset_iff,
    Finset.singleton_subset_iff]
  exact ⟨fun h ↦ ⟨h.1.1, h.1.2, h.2.1⟩, fun h ↦
    ⟨⟨h.1, h.2.1⟩, h.2.2, Finset.singleton_nonempty v |>.mono Finset.subset_union_left,
      hv, h.2.1⟩⟩

/-- The link of a vertex in the complex of proper faces. -/
theorem link_properFaceComplex {v : E} (hv : v ∈ s) :
    (properFaceComplex s hs).link {v} =
      properFaceComplex (s.erase v) (hs.mono (Finset.coe_subset.2 (Finset.erase_subset v s))) := by
  refine SimplicialComplex.ext (Set.ext fun t ↦ ?_)
  show (t.Nonempty ∧ t ⊆ s ∧ t ≠ s) ∧ Disjoint {v} t ∧ ({v} ∪ t).Nonempty ∧ {v} ∪ t ⊆ s ∧
    {v} ∪ t ≠ s ↔ t.Nonempty ∧ t ⊆ s.erase v ∧ t ≠ s.erase v
  rw [Finset.disjoint_singleton_left, Finset.subset_erase, Finset.union_subset_iff,
    Finset.singleton_subset_iff, ← Finset.insert_eq]
  constructor
  · rintro ⟨⟨hne, hts, -⟩, hvt, -, -, hu⟩
    exact ⟨hne, ⟨hts, hvt⟩, fun he ↦ hu (by rw [he, Finset.insert_erase hv])⟩
  · rintro ⟨hne, ⟨hts, hvt⟩, hte⟩
    exact ⟨⟨hne, hts, fun he ↦ hvt (he ▸ hv)⟩, hvt, Finset.insert_nonempty _ _, ⟨hv, hts⟩,
      fun he ↦ hte (by rw [← he, Finset.erase_insert hvt])⟩

/-- Simplices with as many vertices correspond affinely, with their proper faces. -/
theorem exists_bijOn_faceComplex [FiniteDimensional ℝ E] [DecidableEq F] {t : Finset F}
    {ht : AffineIndependent ℝ ((↑) : t → F)} (h : s.card = t.card) :
    ∃ f : E → F, IsPiecewiseAffineBijOn f (faceComplex s hs).space (faceComplex t ht).space ∧
      IsPiecewiseAffineBijOn f (properFaceComplex s hs).space (properFaceComplex t ht).space := by
  classical
  let e : s ≃ t := Fintype.equivOfCardEq (by simpa using h)
  let P : E → F := fun u ↦ if hu : u ∈ s then e ⟨u, hu⟩ else 0
  have hP : ∀ u ∈ s, P u ∈ t := fun u hu ↦ by simp [P, hu]
  have hPi : InjOn P s := fun u hu u' hu' he ↦ by
    simp only [P, dif_pos (Finset.mem_coe.1 hu), dif_pos (Finset.mem_coe.1 hu')] at he
    simpa using e.injective (Subtype.ext he)
  have hPs : ∀ u ⊆ s, (u.image P).card = u.card := fun u hu ↦
    Finset.card_image_of_injOn (hPi.mono (Finset.coe_subset.2 hu))
  have himg : s.image P = t := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hP)
    ((hPs s subset_rfl).symm ▸ h.ge)
  set f := vertexMap (faceComplex s hs) P
  have hface : ∀ u : Finset E, u ⊆ s → f '' convexHull ℝ (u : Set E) =
      convexHull ℝ ((u.image P : Finset F) : Set F) := fun u hu ↦ by
    rcases u.eq_empty_or_nonempty with rfl | hne
    · simp
    have huf : u ∈ (faceComplex s hs).faces := ⟨hne, hu⟩
    obtain ⟨g, hg⟩ := exists_affine_interpolation ((faceComplex s hs).indep huf) P
    rw [show f '' convexHull ℝ (u : Set E) = g '' convexHull ℝ (u : Set E) from
      image_congr fun x hx ↦ vertexMap_eq_affine huf hx hg]
    refine ((g : E →ᵃ[ℝ] F).image_convexHull _).trans ?_
    rw [Finset.coe_image]
    exact congrArg _ (image_congr fun x hx ↦ hg x hx)
  have hinj : InjOn f (faceComplex s hs).space := fun x hx y hy he ↦ by
    rw [space_faceComplex] at hx hy
    rcases s.eq_empty_or_nonempty with rfl | hne
    · simp at hx
    have hsf : s ∈ (faceComplex s hs).faces := ⟨hne, subset_rfl⟩
    obtain ⟨-, -, hxs, hxe⟩ := bary_spec hsf hx
    obtain ⟨-, -, hys, hye⟩ := bary_spec hsf hy
    simp only [f, vertexMap_eq_sum hsf hx, vertexMap_eq_sum hsf hy] at he
    let back : F → E := Function.invFunOn P s
    have hb : ∀ u ∈ s, back (P u) = u := fun u hu ↦ hPi.leftInvOn_invFunOn hu
    have hsum : ∀ w : E → ℝ, ∑ u ∈ s, w u • P u = ∑ z ∈ t, w (back z) • z := fun w ↦ by
      rw [← himg, Finset.sum_image hPi]
      exact Finset.sum_congr rfl fun u hu ↦ by rw [hb u hu]
    have hsum₁ : ∀ w : E → ℝ, ∑ z ∈ t, w (back z) = ∑ u ∈ s, w u := fun w ↦ by
      rw [← himg, Finset.sum_image hPi]
      exact Finset.sum_congr rfl fun u hu ↦ by rw [hb u hu]
    rw [hsum, hsum] at he
    have hw := weights_unique ht (w := fun z ↦ bary (faceComplex s hs) (back z) x)
      (w' := fun z ↦ bary (faceComplex s hs) (back z) y)
      (by rw [hsum₁ (fun u ↦ bary (faceComplex s hs) u x),
        hsum₁ (fun u ↦ bary (faceComplex s hs) u y), hxs, hys]) he
    rw [← hxe, ← hye]
    exact Finset.sum_congr rfl fun u hu ↦ by
      have := hw (P u) (hP u hu)
      simp only [hb u hu] at this
      rw [this]
  have hpa := isPiecewiseAffineOn_vertexMap (finite_faceComplex (hs := hs)) P
  have hsub : (properFaceComplex s hs).space ⊆ (faceComplex s hs).space :=
    space_properFaceComplex_subset.trans space_faceComplex.ge
  suffices he : f '' (faceComplex s hs).space = (faceComplex t ht).space ∧
      f '' (properFaceComplex s hs).space = (properFaceComplex t ht).space from
    ⟨f, ⟨hpa, he.1 ▸ hinj.bijOn_image⟩, ⟨hpa.mono hsub, he.2 ▸ (hinj.mono hsub).bijOn_image⟩⟩
  constructor
  · rw [space_faceComplex, space_faceComplex, hface s subset_rfl, himg]
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨u, ⟨hne, hus, hne'⟩, hxu⟩ := mem_space_iff.1 hx
      refine mem_space_iff.2 ⟨u.image P, ⟨hne.image P, himg ▸ Finset.image_subset_image hus,
        fun he ↦ hne' (Finset.eq_of_subset_of_card_le hus ?_)⟩,
          (hface u hus).subset (mem_image_of_mem f hxu)⟩
      rw [← hPs u hus, he, h]
    · intro hy
      obtain ⟨r, ⟨hne, hrt, hne'⟩, hyr⟩ := mem_space_iff.1 hy
      have hr : (s.filter (P · ∈ r)).image P = r := by
        ext z
        simp only [Finset.mem_image, Finset.mem_filter]
        refine ⟨fun ⟨u, ⟨_, hu⟩, he⟩ ↦ he ▸ hu, fun hz ↦ ?_⟩
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (himg.symm ▸ hrt hz)
        exact ⟨u, ⟨hu, hz⟩, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (hface (s.filter (P · ∈ r)) (Finset.filter_subset _ _)).superset
        (by rw [hr]; exact hyr)
      refine ⟨x, mem_space_iff.2 ⟨s.filter (P · ∈ r), ⟨?_, Finset.filter_subset _ _,
        fun he ↦ hne' ?_⟩, hx⟩, rfl⟩
      · exact Finset.image_nonempty.1 (hr.symm ▸ hne)
      · rw [← hr, he, himg]

end Faces

section Equiv

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {K : SimplicialComplex ℝ E}
  {L : SimplicialComplex ℝ F}

/-- A piecewise-affine bijection of finite polyhedra is a piecewise-linear homeomorphism. -/
theorem nonempty_plEquiv_of_bijOn (hK : K.faces.Finite) (hL : L.faces.Finite) {f : E → F}
    (hf : IsPiecewiseAffineBijOn f K.space L.space) : Nonempty (PLEquiv K L) := by
  obtain ⟨g, hg, hgf⟩ := exists_symm_space hK hf
  obtain ⟨K', hK', hsK, haK⟩ := exists_subdivision_affineOn hK hf.isPiecewiseAffineOn
  obtain ⟨L', hL', hsL, haL⟩ := exists_subdivision_affineOn hL hg.isPiecewiseAffineOn
  refine ⟨{ toFun := fun x ↦ ⟨f x, hf.bijOn.mapsTo x.2⟩
            invFun := fun y ↦ ⟨g y, hg.bijOn.mapsTo y.2⟩
            left_inv := fun x ↦ Subtype.ext (hgf.1 x.2)
            right_inv := fun y ↦ Subtype.ext (hgf.2 y.2)
            isPLMap_toFun := ⟨hK, K', hK', hsK.space_eq, fun s hs ↦ ?_⟩
            isPLMap_invFun := ⟨hL, L', hL', hsL.space_eq, fun s hs ↦ ?_⟩ }⟩
  · obtain ⟨a, ha⟩ := haK s hs
    exact ⟨a, fun x hx ↦ ha hx⟩
  · obtain ⟨a, ha⟩ := haL s hs
    exact ⟨a, fun x hx ↦ ha hx⟩

omit [FiniteDimensional ℝ F] in
/-- A piecewise-linear homeomorphism is a piecewise-affine bijection of the spaces. -/
theorem exists_bijOn_of_plEquiv (e : PLEquiv K L) :
    ∃ f : E → F, IsPiecewiseAffineBijOn f K.space L.space := by
  classical
  let f : E → F := fun x ↦ if hx : x ∈ K.space then (e.toFun ⟨x, hx⟩ : F) else 0
  have hf : ∀ x : K.space, f x = (e.toFun x : F) := fun x ↦ dif_pos x.2
  refine ⟨f, TetrahedralGluing.isPiecewiseAffineOn_of_isPLMap e.isPLMap_toFun hf,
    fun x hx ↦ hf ⟨x, hx⟩ ▸ (e.toFun ⟨x, hx⟩).2, fun x hx y hy he ↦ ?_, fun y hy ↦
      ⟨e.invFun ⟨y, hy⟩, (e.invFun ⟨y, hy⟩).2, ?_⟩⟩
  · rw [hf ⟨x, hx⟩, hf ⟨y, hy⟩] at he
    exact congrArg Subtype.val (e.toEquiv.injective (Subtype.ext he))
  · rw [hf]
    exact congrArg Subtype.val (e.right_inv ⟨y, hy⟩)

end Equiv

open StandardSimplex

/-- The coordinate vectors are different. -/
theorem injective_single (n : ℕ) :
    Function.Injective fun i : Fin n ↦ (Pi.single i 1 : Fin n → ℝ) := fun i j h ↦ by
  simpa [Pi.single_apply, eq_comm] using congrFun h i

/-- The standard simplex is carried to the simplex on the coordinate vectors, and so is its
boundary. -/
theorem nonempty_plEquiv_verts (n : ℕ) :
    Nonempty (PLEquiv (stdSimplex n) (faceComplex (verts n) (affineIndependent_verts n))) ∧
      Nonempty (PLEquiv (stdSimplexBoundary n)
        (properFaceComplex (verts n) (affineIndependent_verts n))) := by
  classical
  set Φ := (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin (n + 1))).toLinearMap
  have hΦ : Function.Injective Φ := (Finsupp.linearEquivFunOnFinite ℝ ℝ (Fin (n + 1))).injective
  have hsingle : ∀ i, Φ (Finsupp.single i 1) = Pi.single i 1 := fun i ↦ by
    simp [Φ]
  have key : ∀ (P : PreAbstractSimplicialComplex (Fin (n + 1)))
      (L : SimplicialComplex ℝ (Fin (n + 1) → ℝ)), L.faces.Finite →
      L.faces = Finset.image (fun i ↦ Pi.single i (1 : ℝ)) '' P.faces →
      Nonempty (PLEquiv (onFinsupp (𝕜 := ℝ) P) L) := by
    intro P L hL hLf
    have hfin : (onFinsupp (𝕜 := ℝ) P).faces.Finite := (Set.toFinite _).image _
    have hL' : L = (onFinsupp (𝕜 := ℝ) P).imageOfInjOn Φ hΦ.injOn := by
      refine SimplicialComplex.ext ?_
      rw [hLf]
      show _ = (fun s ↦ s.image Φ) '' ((fun u ↦ u.image fun i ↦ Finsupp.single i (1 : ℝ)) '' P.faces)
      rw [image_image]
      refine image_congr fun u _ ↦ ?_
      rw [Finset.image_image]
      exact Finset.image_congr fun i _ ↦ (hsingle i).symm
    refine ⟨PLEquiv.ofLinearBijOn hfin hL Φ ?_⟩
    rw [hL', space_imageOfInjOn]
    exact hΦ.injOn.bijOn_image
  have hi : Function.Injective fun i : Fin (n + 1) ↦ (Pi.single i 1 : Fin (n + 1) → ℝ) :=
    injective_single _
  refine ⟨key _ _ finite_faceComplex (Set.ext fun t ↦ ?_),
    key _ _ finite_properFaceComplex (Set.ext fun t ↦ ?_)⟩
  · show t.Nonempty ∧ t ⊆ verts n ↔ _
    refine ⟨fun ht ↦ ?_, ?_⟩
    · obtain ⟨u, -, rfl⟩ := Finset.subset_image_iff.1 ht.2
      exact ⟨u, Finset.image_nonempty.1 ht.1, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(show u.Nonempty from hu).image _,
        Finset.image_subset_image (Finset.subset_univ u)⟩
  · show t.Nonempty ∧ t ⊆ verts n ∧ t ≠ verts n ↔ _
    refine ⟨fun ht ↦ ?_, ?_⟩
    · obtain ⟨u, -, rfl⟩ := Finset.subset_image_iff.1 ht.2.1
      exact ⟨u, ⟨Finset.image_nonempty.1 ht.1, fun h ↦ ht.2.2 (h ▸ rfl)⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hu'⟩, rfl⟩
      exact ⟨hu.image _, Finset.image_subset_image (Finset.subset_univ u),
        fun h ↦ hu' (Finset.image_injective hi h)⟩

variable [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E}

/-- Balls are carried onto simplices. -/
theorem isCombinatorialBall_iff (hK : K.faces.Finite) {n : ℕ} :
    K.IsCombinatorialBall n ↔ ∃ f : E → Fin (n + 1) → ℝ, IsPiecewiseAffineBijOn f K.space
      (faceComplex (verts n) (affineIndependent_verts n)).space := by
  obtain ⟨⟨e⟩, -⟩ := nonempty_plEquiv_verts n
  refine ⟨fun ⟨h⟩ ↦ exists_bijOn_of_plEquiv (h.trans e), fun ⟨f, hf⟩ ↦ ?_⟩
  obtain ⟨h⟩ := nonempty_plEquiv_of_bijOn hK finite_faceComplex hf
  exact ⟨h.trans e.symm⟩

/-- Spheres are carried onto boundaries of simplices. -/
theorem isCombinatorialSphere_iff (hK : K.faces.Finite) {n : ℕ} :
    K.IsCombinatorialSphere n ↔ ∃ f : E → Fin (n + 2) → ℝ, IsPiecewiseAffineBijOn f K.space
      (properFaceComplex (verts (n + 1)) (affineIndependent_verts (n + 1))).space := by
  obtain ⟨-, ⟨e⟩⟩ := nonempty_plEquiv_verts (n + 1)
  refine ⟨fun ⟨h⟩ ↦ exists_bijOn_of_plEquiv (h.trans e), fun ⟨f, hf⟩ ↦ ?_⟩
  obtain ⟨h⟩ := nonempty_plEquiv_of_bijOn hK finite_properFaceComplex hf
  exact ⟨h.trans e.symm⟩

omit [FiniteDimensional ℝ E] in
/-- The coordinate vectors are as many as the coordinates. -/
theorem card_verts (n : ℕ) : (verts n).card = n + 1 := by
  rw [verts, Finset.card_image_of_injective _ (injective_single _),
    Finset.card_univ, Fintype.card_fin]

/-- The complex of faces of a simplex is a ball. -/
theorem isCombinatorialBall_faceComplex [DecidableEq E] {n : ℕ} {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (h : s.card = n + 1) :
    (faceComplex s hs).IsCombinatorialBall n := by
  obtain ⟨f, hf, -⟩ := exists_bijOn_faceComplex (hs := hs) (t := verts n)
    (ht := affineIndependent_verts n) (h.trans (card_verts n).symm)
  exact (isCombinatorialBall_iff finite_faceComplex).2 ⟨f, hf⟩

/-- The complex of proper faces of a simplex is a sphere. -/
theorem isCombinatorialSphere_properFaceComplex [DecidableEq E] {n : ℕ} {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (h : s.card = n + 2) :
    (properFaceComplex s hs).IsCombinatorialSphere n := by
  obtain ⟨f, -, hf⟩ := exists_bijOn_faceComplex (hs := hs) (t := verts (n + 1))
    (ht := affineIndependent_verts (n + 1)) (h.trans (card_verts (n + 1)).symm)
  exact (isCombinatorialSphere_iff finite_properFaceComplex).2 ⟨f, hf⟩

variable [FiniteDimensional ℝ F] {L : SimplicialComplex ℝ F} {f : E → F}

/-- Balls go to balls under piecewise-affine bijections. -/
theorem isCombinatorialBall_of_bijOn (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hf : IsPiecewiseAffineBijOn f K.space L.space) {n : ℕ} (h : L.IsCombinatorialBall n) :
    K.IsCombinatorialBall n := by
  obtain ⟨g, hg⟩ := (isCombinatorialBall_iff hL).1 h
  exact (isCombinatorialBall_iff hK).2 ⟨g ∘ f, hg.comp hf⟩

/-- Spheres go to spheres under piecewise-affine bijections. -/
theorem isCombinatorialSphere_of_bijOn (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hf : IsPiecewiseAffineBijOn f K.space L.space) {n : ℕ} (h : L.IsCombinatorialSphere n) :
    K.IsCombinatorialSphere n := by
  obtain ⟨g, hg⟩ := (isCombinatorialSphere_iff hL).1 h
  exact (isCombinatorialSphere_iff hK).2 ⟨g ∘ f, hg.comp hf⟩

end HandleCalculus
