/-
Tests of the image of a generalized framed link under an embedding of surfaces.
-/
import Canon.Published2.RogerYang.LinkImage
import Canon.Lemmas.Skein.RogerYang.PlaneLinks

/-!
# Tests of the image of a generalized framed link

* A point of the image of a link lies over the image of a point of the link, at the same height.
  The empty link goes to the empty link, a stack to the stack of the images, and different links
  have different images.
* The image is functorial, and a diffeomorphism carries the links of one surface onto those of the
  other.
* The half-turn of the plane with three punctures on a line carries the arc between the left two
  punctures to the arc between the right two.
-/

namespace Published2.RogerYang.LinkImageSanity

open scoped Manifold ContDiff
open Function Set Skein.RogerYang

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {S' : Type*} [TopologicalSpace S']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S'] [T2Space S']
  {S'' : Type*} [TopologicalSpace S''] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'']
  [IsManifold (𝓡 2) ∞ S''] [T2Space S''] {V : Set S'} {f : S → S'} {g : S' → S''}

section Links

variable (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) (hinj : Injective f)

/-- A point is in the image of a link when it lies over the image of a point of the surface over
which the link has a point of the same height. -/
theorem mem_mapLink_iff (L : Link (f ⁻¹' V)) (y : S') (t : ℝ) :
    (y, t) ∈ (mapLink hf hinj L).1 ↔ ∃ x, f x = y ∧ (x, t) ∈ L.1 := by
  constructor
  · rintro ⟨⟨x, t⟩, h, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    exact ⟨x, rfl, h⟩
  · rintro ⟨x, rfl, h⟩
    exact ⟨(x, t), h, rfl⟩

/-- The image of the empty link is empty. -/
theorem mapLink_empty : mapLink hf hinj (Link.empty (f ⁻¹' V)) = Link.empty V :=
  Subtype.ext (image_empty _)

/-- The image of a stack is the stack of the images. -/
theorem mapLink_stack (L L' : Link (f ⁻¹' V)) :
    mapLink hf hinj (L.stack L') = (mapLink hf hinj L).stack (mapLink hf hinj L') := by
  refine Subtype.ext ?_
  show Prod.map f id '' (_ ∪ _) = (_ '' (Prod.map f id '' _)) ∪ (_ '' (Prod.map f id '' _))
  simp only [image_union, image_image]
  rfl

/-- Different links have different images. -/
theorem mapLink_injective : Injective (mapLink (V := V) hf hinj) := fun _ _ h =>
  Subtype.ext ((hinj.prodMap injective_id).image_injective (congrArg Subtype.val h))

/-- The identity of a surface keeps every link. -/
theorem mapLink_id (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (id : S' → S')) (L : Link V) :
    mapLink hf injective_id L = L :=
  Subtype.ext (by
    show Prod.map id id '' L.1 = L.1
    simp)

/-- The image under a composite is the image of the image. -/
theorem mapLink_comp {V : Set S''} (hg : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ g)
    (hginj : Injective g) (hgf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (g ∘ f))
    (L : Link (f ⁻¹' (g ⁻¹' V))) :
    mapLink hg hginj (mapLink hf hinj L) = mapLink hgf (hginj.comp hinj) L :=
  Subtype.ext (by
    show Prod.map g id '' (Prod.map f id '' L.1) = Prod.map (g ∘ f) id '' L.1
    rw [image_image]
    rfl)

/-- A diffeomorphism carries the links of one surface onto the links of the other. -/
theorem mapLink_surjective (Φ : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S') :
    Surjective (mapLink (V := V) Φ.isLocalDiffeomorph Φ.injective) := by
  intro L
  have hV : Φ.symm ⁻¹' (Φ ⁻¹' V) = V := by
    ext y
    simp
  have key : LeftInverse (Prod.map Φ (id : ℝ → ℝ)) (Prod.map Φ.symm id) := fun p =>
    Prod.ext (Φ.apply_symm_apply p.1) rfl
  obtain ⟨L', hL'⟩ : ∃ L' : Link (Φ.symm ⁻¹' (Φ ⁻¹' V)), L'.1 = L.1 := by
    rw [hV]
    exact ⟨L, rfl⟩
  exact ⟨mapLink Φ.symm.isLocalDiffeomorph Φ.symm.injective L', Subtype.ext ((key.image_image _).trans hL')⟩

end Links

/-! ### An example: the half-turn of the plane -/

/-- The half-turn of the plane about the origin is a diffeomorphism. -/
theorem isLocalDiffeomorph_neg :
    IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ fun x : EuclideanSpace ℝ (Fin 2) => -x :=
  (ContinuousLinearEquiv.neg ℝ).toDiffeomorph.isLocalDiffeomorph

/-- The half-turn about the middle one of three punctures on a line carries the arc from the left
puncture to the middle one to the arc from the middle one to the right one. -/
theorem mapLink_halfTurn
    (h : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ fun x : EuclideanSpace ℝ (Fin 2) => -x) :
    ∃ (L : Link ((fun x => -x) ⁻¹' Plane.threePunctures)) (L' : Link Plane.threePunctures),
      L.1 = Plane.graphBand 0 0 (-5) 0 '' Skein.bandRect ∧
        L'.1 = Plane.graphBand 0 0 0 5 '' Skein.bandRect ∧ mapLink h neg_injective L = L' := by
  have hV : ∀ x y : ℝ, -Plane.point x y = Plane.point (-x) (-y) := fun x y => by
    ext i
    fin_cases i <;> simp [Plane.point]
  obtain ⟨L', hL'⟩ := Plane.exists_link_segment 0 (a := 0) (b := 5) (.inr ⟨rfl, rfl⟩)
  obtain ⟨L, hL⟩ := Plane.exists_link_graphBand (g := 0) (z := 0) (a := -5) (b := 0)
    (V := (fun x => -x) ⁻¹' Plane.threePunctures) contDiff_const contDiff_const (by norm_num)
    (by simp [hV, Plane.mem_threePunctures]) (by simp [hV, Plane.mem_threePunctures])
    fun t ht => by
      rw [mem_preimage, hV, Plane.mem_threePunctures]
      rintro ⟨-, h | h | h⟩ <;> linarith [ht.1, ht.2]
  refine ⟨L, L', hL, hL', Subtype.ext (Set.ext fun ⟨y, t⟩ => ?_)⟩
  have e : (y, t) ∈ (mapLink h neg_injective L).1 ↔ (-y, t) ∈ L.1 :=
    (mem_mapLink_iff _ _ _ _ _).trans
      ⟨fun ⟨x, hx, h⟩ => by rwa [← hx, neg_neg], fun h => ⟨-y, neg_neg y, h⟩⟩
  rw [e, hL', hL, Plane.mem_image_graphBand (by norm_num), Plane.mem_image_graphBand (by norm_num)]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by simpa using h2, by simpa using h1, by simpa using h3, by simpa using h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by simpa using h2, by simpa using h1, by simpa using h3, by simpa using h4⟩

end Published2.RogerYang.LinkImageSanity
