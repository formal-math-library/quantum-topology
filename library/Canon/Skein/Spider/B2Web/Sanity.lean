/-
Checks of the B2 spider.
-/
import Canon.Skein.Spider.B2Spider.Sanity
import Canon.Skein.Spider.B2Web
import Canon.Lemmas.WebCategory.Invariants
import Canon.Lemmas.Skein.Spider.B2.Square
import Canon.Lemmas.Skein.Spider.B2.Model
import Canon.Lemmas.Skein.Spider.B2.Corners
import Canon.Lemmas.Skein.Spider.B2.CrossTriangle

/-!
# The B2 spider: values, a model and basis webs

The empty web, a trivalent and a tetravalent vertex are
non-elliptic; loops, double edges and small faces are not.  At a parameter that is no root of unity
the invariant tensors of the two fundamental modules show that loops and bigon can have no other
values in the spider.  A tetravalent vertex satisfies the source's relations for a capped vertex and
for a bigon and a triangle of them, and at `q = 1` it is independent of the pairing of its legs.
-/

namespace Skein.B2.Sanity

open CategoryTheory PresentedBicategory PlanarWebSignature QuantumGroup Strand

variable {K : Type} [CommRing K] (v : Kˣ)

/-- The tetravalent vertex stands for `H - A`. -/
theorem expand_cross :
    expand K [([], .vertex none, [])] = layerProd K hLayers - layerProd K aLayers := by
  simp [expand, expandPiece, crossWeb]

/-- A trivalent web stands for itself. -/
theorem expand_trivalent (i : Fin 3) :
    expand K [([], .vertex (some i), [])] = layerProd K [([], .vertex i, [])] := by
  simp [expand, expandPiece, layer, layerProd]

/-- The vertices of the extended signature have three or four legs. -/
theorem legs_length (w : extendedSignature.Vertex) :
    (extendedSignature.legs w).length ∈ [1, 2, 3, 4] := by
  rcases w with _ | i
  · decide
  · fin_cases i <;> decide

/-- The parity state sum of a loop is even. -/
theorem loop_even (c : Strand) (τ o : List (Fin 2)) (h : τ.length = 0) :
    Even (parityValue (S := extendedSignature) [([], .cup c, []), ([], .cap c, [])] τ o) := by
  obtain rfl := List.length_eq_zero_iff.1 h
  rw [parityValue_apply]
  simp only [List.map_cons, List.map_nil, shapeLayer, Piece.shape]
  by_cases ho : o = []
  · subst ho; decide
  · simp [StateSum.evalLayers, Shape.value, StateSum.coeffOf, Ne.symm ho]

/-- The parity state sum of a monogon is even. -/
theorem monogon_even (a : Bool) (τ o : List (Fin 2)) (h : τ.length = 0) :
    Even (parityValue (monogonLayers a) τ o) := by
  obtain rfl := List.length_eq_zero_iff.1 h
  rw [parityValue_apply]
  by_cases ho : o ∈ (StateSum.evalLayers Shape.value ((monogonLayers a).map shapeLayer) []).map
      Prod.snd
  · cases a <;> revert o ho <;> decide
  · rw [StateSum.coeffOf, List.sum_eq_zero]
    · exact ⟨0, rfl⟩
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact if_neg fun he => ho (List.mem_map.2 ⟨p, hp, he⟩)

/-- A web with at most one vertex and an odd state sum is non-elliptic. -/
theorem isNonElliptic_of_small {t : List extendedSignature.Colour}
    (d₀ : extendedSignature.Web [] t) (hv : vertexCount d₀.1 ≤ 1) {o : List (Fin 2)}
    (ho : Odd (parityValue d₀.1 [] o)) : IsNonElliptic (Quot.mk _ d₀) := by
  intro d hd
  have hi : Isotopic d d₀ := Quot.eqvGen_exact hd
  rw [← hi.parityValue_eq legs_length (σ := []) rfl] at ho
  rw [← hi.vertexCount_eq] at hv
  refine ⟨fun h => ?_, fun l h => ?_, fun a h => ?_, fun a b h => ?_, fun a b e h => ?_⟩
  · have := h.vertexCount_le
    simp [vertexCount, doubleEdgeLayers, Piece.vertexNumber] at this hv
    omega
  · exact not_contains_of_even legs_length (σ := []) rfl ho
      (fun τ o' hτ => loop_even l τ o' (by simpa using hτ)) h
  · exact not_contains_of_even legs_length (σ := []) rfl ho
      (fun τ o' hτ => monogon_even a τ o' (by simpa using hτ)) h
  · have := h.vertexCount_le
    simp [vertexCount, bigonFaceLayers, Piece.vertexNumber] at this hv
    omega
  · have := h.vertexCount_le
    simp [vertexCount, triangleFaceLayers, Piece.vertexNumber] at this hv
    omega

/-- The empty web is a basis web. -/
theorem empty_isNonElliptic :
    IsNonElliptic (Quot.mk _ (⟨[], rfl⟩ : extendedSignature.Web [] [])) :=
  isNonElliptic_of_small _ (by simp [vertexCount]) (o := []) (by rw [parityValue_apply]; decide)

/-- A single trivalent vertex is a basis web. -/
theorem vertex_isNonElliptic :
    IsNonElliptic (Quot.mk _ (⟨[([], .vertex (some 0), [])], by repeat' constructor⟩ :
      extendedSignature.Web [] [single, single, double])) :=
  isNonElliptic_of_small _ (by decide) (o := [0, 0, 0]) (by rw [parityValue_apply]; decide)

/-- A single tetravalent vertex is a basis web. -/
theorem cross_isNonElliptic :
    IsNonElliptic (Quot.mk _ (⟨[([], .vertex none, [])], by repeat' constructor⟩ :
      extendedSignature.Web [] [single, single, single, single])) :=
  isNonElliptic_of_small _ (by decide) (o := [0, 0, 0, 0]) (by rw [parityValue_apply]; decide)

/-- A web contains itself. -/
theorem contains_self {s t : List extendedSignature.Colour} (d : extendedSignature.Web s t) :
    Contains d d := by
  refine ⟨[], [], [], [], d, ?_, ?_, ?_, Relation.EqvGen.refl d⟩
  · simp [isDiag_nil_iff]
  · simp [isDiag_nil_iff]
  · simp [whiskLayers]

/-- An internal double edge, a loop and faces with one to three sides are excluded. -/
theorem not_isNonElliptic (l : Strand) (a b e : Bool) :
    ¬ IsNonElliptic (Quot.mk _ (⟨_, doubleEdgeLayers_isWeb⟩ :
        extendedSignature.Web [] [single, single, single, single])) ∧
      ¬ IsNonElliptic (Quot.mk _ (⟨_, loop_isWeb l⟩ : extendedSignature.Web [] [])) ∧
      ¬ IsNonElliptic (Quot.mk _
        (⟨_, monogonLayers_isWeb a⟩ : extendedSignature.Web [] (cornerOuter a))) ∧
      ¬ IsNonElliptic (Quot.mk _
        (⟨_, bigonFaceLayers_isWeb a b⟩ : extendedSignature.Web [] (cornerOuter a ++ cornerOuter b))) ∧
      ¬ IsNonElliptic (Quot.mk _ (⟨_, triangleFaceLayers_isWeb a b e⟩ :
        extendedSignature.Web [] (cornerOuter a ++ cornerOuter b ++ cornerOuter e))) :=
  ⟨fun h => (h _ rfl).1 (contains_self _), fun h => (h _ rfl).2.1 l (contains_self _),
    fun h => (h _ rfl).2.2.1 a (contains_self _),
    fun h => (h _ rfl).2.2.2.1 a b (contains_self _),
    fun h => (h _ rfl).2.2.2.2 a b e (contains_self _)⟩

/-- The two strands differ and are their own duals; the vertex has two singles and a double, and
the corners leave one double or two singles outside. -/
theorem signature_values : single ≠ double ∧ signature.dual single = single ∧
    signature.legs 0 = [single, single, double] ∧ signature.legs 1 = [single, double, single] ∧
      extendedSignature.legs none = [single, single, single, single] ∧
        cornerOuter false = [double] ∧ cornerOuter true = [single, single] := by
  decide

/-- The basis web of the empty web is the identity of the empty word, and so not zero at `q = 1`
over `ℤ`. -/
theorem exists_basisWeb_empty_ne_zero :
    ∃ h : IsNonElliptic (Quot.mk _ (⟨[], rfl⟩ : extendedSignature.Web [] [])),
      basisWeb (1 : ℤˣ) ⟨_, h⟩ ≠ 0 := by
  refine ⟨empty_isNonElliptic, fun h => id_ne_zero (Eq.trans ?_ h)⟩
  exact Hom₂.mk_congr (by simp [expand])

/-- A face with four single sides and four double legs. -/
def squareFace : extendedSignature.Web [] [double, double, double, double] :=
  ⟨[([], .vertex (some 2), []), ([double, single, single], .vertex (some 0), []),
      ([double, single], .cap single, [single, double]),
      ([double, single], .vertex (some 1), [single, double]),
      ([double], .cap single, [double, single, single, double]),
      ([double, double, single], .vertex (some 1), [single, double]),
      ([double, double], .cap single, [double, single, single, double]),
      ([double, double, double], .cap single, [double])],
    by repeat' constructor⟩

/-- A face with four sides is non-elliptic, so fewer than four sides is the exact bound. -/
theorem squareFace_isNonElliptic : IsNonElliptic (Quot.mk _ squareFace) :=
  Square.square_isNonElliptic

/-- A loop between two strands is elliptic. -/
theorem loop_between_elliptic :
    ¬ IsNonElliptic (Quot.mk _ (⟨[([single], .cup single, [double]),
        ([single], .cap single, [double])], by repeat' constructor⟩ :
      extendedSignature.Web [single, double] [single, double])) := fun h =>
  (h _ rfl).2.1 single ⟨[single], [double], [], [], _, by repeat' constructor,
    by repeat' constructor, rfl, Relation.EqvGen.refl _⟩

/-- The empty basis web is the identity of the empty word, which is not zero at `q = 1` over
`ℤ`. -/
theorem basisWeb_empty :
    basisWeb v ⟨_, empty_isNonElliptic⟩ = 𝟙 (⟨[]⟩ : Spider v) ∧
      basisWeb (1 : ℤˣ) ⟨_, empty_isNonElliptic⟩ ≠ 0 := by
  have h : ∀ {R : Type} [CommRing R] (w : Rˣ),
      basisWeb w ⟨_, empty_isNonElliptic⟩ = 𝟙 (⟨[]⟩ : Spider w) := fun w =>
    Hom₂.mk_congr (by simp [expand])
  exact ⟨h v, by rw [h]; exact id_ne_zero⟩

/-- The basis web of a trivalent vertex is the vertex of the spider. -/
theorem basisWeb_vertex :
    basisWeb v ⟨_, vertex_isNonElliptic⟩ =
      PlanarWebCategory.vertex (relations v) (0 : Fin 3) := by
  rw [PlanarWebCategory.vertex, PlanarWebCategory.eqToHom_eq_homMk]
  exact Hom₂.mk_congr (by simp [expand, expandPiece, layer])

/-- The basis web of a tetravalent vertex is the web of a double edge less the pairing `12|34`. -/
theorem basisWeb_cross (hH : signature.IsWeb [] [single, single, single, single] hLayers)
    (hA : signature.IsWeb [] [single, single, single, single] aLayers) :
    basisWeb v ⟨_, cross_isNonElliptic⟩ =
      PlanarWebCategory.homMk (layerProd K hLayers - layerProd K aLayers)
        (sub_mem (prod_mem_cells hH) (prod_mem_cells hA)) :=
  Hom₂.mk_congr (expand_cross (K := K))

/-- At `q = 1` the basis web of the empty word is the identity, and no non-zero integer kills it. -/
theorem basisWeb_empty_one :
    ∃ he : IsNonElliptic (Quot.mk _ (⟨[], rfl⟩ : extendedSignature.Web [] [])),
      basisWeb (1 : ℤˣ) ⟨_, he⟩ = 𝟙 (⟨[]⟩ : Spider (1 : ℤˣ)) ∧
      ∀ n : ℤ, n • 𝟙 (⟨[]⟩ : Spider (1 : ℤˣ)) = 0 → n = 0 := by
  refine ⟨empty_isNonElliptic, (basisWeb_empty (1 : ℤˣ)).1, fun n h => ?_⟩
  have := PlanarWebCategory.stateOp_eq_of_homMk_eq classicalModel
    (fun _ _ _ hρ _ _ hs => classical_vanishes hρ hs) (m := n • 1) (n := 0)
    (hm := Submodule.smul_mem _ _ (one_mem_cells () _)) (hn := zero_mem _)
    (((Hom₂.mk_smul n (one_mem_cells () _)).trans h).trans Hom₂.mk_zero.symm)
    (σ := ([] : List (Fin 5))) List.Forall₂.nil
  have e := DFunLike.congr_fun this []
  rw [map_smul, LinearMap.smul_apply, Finsupp.smul_apply, stateOp_one, map_zero] at e
  simpa using e

/-- At `q = 1` the basis web of a tetravalent vertex is `H - A`, where no non-zero integer
kills `A`. -/
theorem basisWeb_cross_one (hH : signature.IsWeb [] [single, single, single, single] hLayers)
    (hA : signature.IsWeb [] [single, single, single, single] aLayers)
    (hc : extendedSignature.IsWeb [] [single, single, single, single] [([], .vertex none, [])]) :
    ∃ he : IsNonElliptic (Quot.mk _ (⟨[([], .vertex none, [])], hc⟩ :
      extendedSignature.Web [] [single, single, single, single])),
      basisWeb (1 : ℤˣ) ⟨_, he⟩ =
        PlanarWebCategory.homMk (layerProd ℤ hLayers - layerProd ℤ aLayers)
          (sub_mem (prod_mem_cells hH) (prod_mem_cells hA)) ∧
      ∀ n : ℤ, (PlanarWebCategory.homMk (n • layerProd ℤ aLayers)
        (Submodule.smul_mem _ n (prod_mem_cells hA)) :
          (⟨[]⟩ : Spider (1 : ℤˣ)) ⟶ ⟨[single, single, single, single]⟩) = 0 → n = 0 := by
  refine ⟨cross_isNonElliptic, basisWeb_cross (1 : ℤˣ) hH hA, fun n h => ?_⟩
  have := PlanarWebCategory.stateOp_eq_of_homMk_eq classicalModel
    (fun _ _ _ hρ _ _ hs => classical_vanishes hρ hs) (hn := zero_mem _)
    (h.trans Hom₂.mk_zero.symm) (σ := ([] : List (Fin 5))) List.Forall₂.nil
  have e : stateOp classicalModel.loc (layerProd ℤ aLayers) (Finsupp.single [] 1) [0, 3, 0, 3] =
      1 := by
    rw [show classicalModel.loc = StateSum.locOf classicalValue from rfl, layerProd,
      StateSum.stateOp_prod, StateSum.toFinsupp_apply]
    decide
  have e' := DFunLike.congr_fun this [0, 3, 0, 3]
  rw [map_smul, LinearMap.smul_apply, Finsupp.smul_apply, e, map_zero] at e'
  simpa using e'

/-- In the spider a lollipop and an empty triangle vanish. -/
theorem lollipop_triangle_zero :
    (expandClass v (Quot.mk _ (⟨_, monogonLayers_isWeb false⟩ :
        extendedSignature.Web [] (cornerOuter false))) :
          (⟨[]⟩ : Spider v) ⟶ ⟨[double]⟩) = 0 ∧
      (expandClass v (Quot.mk _ (⟨_, triangleFaceLayers_isWeb false false false⟩ :
          extendedSignature.Web [] (cornerOuter false ++ cornerOuter false ++ cornerOuter false))) :
            (⟨[]⟩ : Spider v) ⟶ ⟨[double, double, double]⟩) = 0 := by
  constructor
  · refine Eq.trans ?_ Hom₂.mk_zero
    refine homMk_eq_of_relation v (hn := zero_mem _) ?_
    rw [sub_zero, show expand K (monogonLayers false) = layerProd K lollipopLayers by
      simp [expand, expandPiece, monogonLayers, lollipopLayers, cornerVertex, cornerOuter,
        layerProd, layer]]
    exact Relation.lollipop
  · refine Eq.trans ?_ Hom₂.mk_zero
    refine homMk_eq_of_relation v (hn := zero_mem _) ?_
    rw [sub_zero, show expand K (triangleFaceLayers false false false) =
        layerProd K triangleLayers by
      simp [expand, expandPiece, triangleFaceLayers, triangleLayers, cornerVertex, cornerOuter,
        layerProd, layer]]
    exact Relation.triangle

/-- An arc on two neighbouring legs of a tetravalent vertex leaves `q² + q + q⁻¹ + q⁻²` times an
arc, in the source's `q = v ^ 2`. -/
theorem cross_capped :
    (expandClass v (Quot.mk _ (⟨_, monogonLayers_isWeb true⟩ :
        extendedSignature.Web [] (cornerOuter true))) :
          (⟨[]⟩ : Spider v) ⟶ ⟨[single, single]⟩) =
      (((v ^ (4 : ℤ) : Kˣ) : K) + ((v ^ (2 : ℤ) : Kˣ) : K) + ((v ^ (-2 : ℤ) : Kˣ) : K) +
          ((v ^ (-4 : ℤ) : Kˣ) : K)) •
        (expandClass v (Quot.mk _ (⟨[([], .cup single, [])], by repeat' constructor⟩ :
          extendedSignature.Web [] [single, single])) :
            (⟨[]⟩ : Spider v) ⟶ ⟨[single, single]⟩) := by
  have hc : layer (S := signature) K [] (.cup single) [] ∈
      webSpan K (S := signature) [] [single, single] :=
    PlanarWebCategory.layer_mem_webSpan rfl rfl
  refine Eq.trans ?_ (((crossWeb_cap v).mk_eq).trans
    ((Hom₂.mk_smul _ hc).trans (congrArg _ ?_)))
  · exact Hom₂.mk_congr (by
      simp [expand, expandPiece, monogonLayers, cornerVertex, cornerOuter, layer])
  · exact Hom₂.mk_congr (by simp [expand, expandPiece, layer])

/-- Two tetravalent vertices joined by two arcs are `-(q + 2 + q⁻¹)` times one of them less
`q² + 2q + 2 + 2q⁻¹ + q⁻²` times the pairing of the legs of each with each other, in the source's
`q = v ^ 2`. -/
theorem cross_bigon :
    (expandClass v (Quot.mk _ (⟨_, bigonFaceLayers_isWeb true true⟩ :
        extendedSignature.Web [] (cornerOuter true ++ cornerOuter true))) :
          (⟨[]⟩ : Spider v) ⟶ ⟨[single, single, single, single]⟩) =
      (-(((v ^ (2 : ℤ) : Kˣ) : K) + 2 + ((v ^ (-2 : ℤ) : Kˣ) : K))) •
          (expandClass v (Quot.mk _ (⟨[([], .vertex none, [])], by repeat' constructor⟩ :
            extendedSignature.Web [] [single, single, single, single])) :
              (⟨[]⟩ : Spider v) ⟶ ⟨[single, single, single, single]⟩) -
        (((v ^ (4 : ℤ) : Kˣ) : K) + 2 * ((v ^ (2 : ℤ) : Kˣ) : K) + 2 +
            2 * ((v ^ (-2 : ℤ) : Kˣ) : K) + ((v ^ (-4 : ℤ) : Kˣ) : K)) •
          (expandClass v (Quot.mk _ (⟨[([], .cup single, []), ([single, single], .cup single, [])],
            by repeat' constructor⟩ :
              extendedSignature.Web [] [single, single, single, single])) :
              (⟨[]⟩ : Spider v) ⟶ ⟨[single, single, single, single]⟩) := by
  have hB := qInt_two_sq v
  have hX := expand_mem (K := K) (show extendedSignature.IsWeb []
    [single, single, single, single] [([], .vertex none, [])] by repeat' constructor)
  have hA := expand_mem (K := K) (show extendedSignature.IsWeb []
    [single, single, single, single] [([], .cup single, []), ([single, single], .cup single, [])] by
      repeat' constructor)
  refine Eq.trans ?_ ((((crossWeb_bigon v).trans (PlanarWebCategory.DiagEq.of_eq
    (crossWeb_bigon v).mem_right ?_)).mk_eq).trans
      ((Hom₂.mk_add (Submodule.smul_mem _ _ hX) (Submodule.smul_mem _ _ hA)).trans
        ((congrArg₂ (· + ·) (Hom₂.mk_smul _ hX) (Hom₂.mk_smul _ hA)).trans
          (by rw [sub_eq_add_neg, ← neg_smul]; rfl))))
  · exact Hom₂.mk_congr (by
      simp [expand, expandPiece, bigonFaceLayers, cornerVertex, cornerOuter, face, layer,
        whisk_whisk, map_mul])
  · rw [show qInt v 2 ^ 2 + loopValue v = ((v ^ (4 : ℤ) : Kˣ) : K) +
        2 * ((v ^ (2 : ℤ) : Kˣ) : K) + 2 + 2 * ((v ^ (-2 : ℤ) : Kˣ) : K) +
          ((v ^ (-4 : ℤ) : Kˣ) : K) by rw [hB, loopValue]; ring, hB]
    rw [sub_eq_add_neg, ← neg_smul]
    simp [expand, expandPiece, layerProd, aLayers, layer]

/-- Three tetravalent vertices around a triangle are `q + 2 + q⁻¹` times the three webs of one
vertex beside an arc plus `q² + 4q + 6 + 4q⁻¹ + q⁻²` times three arcs, in the source's `q = v ^ 2`. -/
theorem cross_triangle :
    (expandClass v (Quot.mk _ (⟨_, triangleFaceLayers_isWeb true true true⟩ :
        extendedSignature.Web [] (cornerOuter true ++ cornerOuter true ++ cornerOuter true))) :
          (⟨[]⟩ : Spider v) ⟶ ⟨[single, single, single, single, single, single]⟩) =
      (((v ^ (2 : ℤ) : Kˣ) : K) + 2 + ((v ^ (-2 : ℤ) : Kˣ) : K)) •
          ((expandClass v (Quot.mk _ (⟨[([], .vertex none, []), ([], .cup single, [single, single, single, single])],
            by repeat' constructor⟩ :
              extendedSignature.Web [] [single, single, single, single, single, single])) :
              (⟨[]⟩ : Spider v) ⟶ ⟨[single, single, single, single, single, single]⟩) +
            (expandClass v (Quot.mk _ (⟨[([], .vertex none, []), ([single, single], .cup single, [single, single])],
            by repeat' constructor⟩ :
              extendedSignature.Web [] [single, single, single, single, single, single])) :
              (⟨[]⟩ : Spider v) ⟶ ⟨[single, single, single, single, single, single]⟩) +
            (expandClass v (Quot.mk _ (⟨[([], .vertex none, []), ([single, single, single, single], .cup single, [])],
            by repeat' constructor⟩ :
              extendedSignature.Web [] [single, single, single, single, single, single])) :
              (⟨[]⟩ : Spider v) ⟶ ⟨[single, single, single, single, single, single]⟩)) +
        (((v ^ (4 : ℤ) : Kˣ) : K) + 4 * ((v ^ (2 : ℤ) : Kˣ) : K) + 6 +
            4 * ((v ^ (-2 : ℤ) : Kˣ) : K) + ((v ^ (-4 : ℤ) : Kˣ) : K)) •
          (expandClass v (Quot.mk _ (⟨[([], .cup single, []), ([single, single], .cup single, []),
            ([single, single, single, single], .cup single, [])],
            by repeat' constructor⟩ :
              extendedSignature.Web [] [single, single, single, single, single, single])) :
              (⟨[]⟩ : Spider v) ⟶ ⟨[single, single, single, single, single, single]⟩) := by
  have hB : qInt v 2 ^ 2 = (((v ^ (2 : ℤ) : Kˣ) : K) + 2 + ((v ^ (-2 : ℤ) : Kˣ) : K)) := qInt_two_sq v
  have h₁ := expand_mem (K := K) (show extendedSignature.IsWeb []
    [single, single, single, single, single, single]
      [([], .vertex none, []), ([], .cup single, [single, single, single, single])] by repeat' constructor)
  have h₂ := expand_mem (K := K) (show extendedSignature.IsWeb []
    [single, single, single, single, single, single]
      [([], .vertex none, []), ([single, single], .cup single, [single, single])] by repeat' constructor)
  have h₃ := expand_mem (K := K) (show extendedSignature.IsWeb []
    [single, single, single, single, single, single]
      [([], .vertex none, []), ([single, single, single, single], .cup single, [])] by repeat' constructor)
  have h₄ := expand_mem (K := K) (show extendedSignature.IsWeb []
    [single, single, single, single, single, single]
      [([], .cup single, []), ([single, single], .cup single, []),
            ([single, single, single, single], .cup single, [])] by repeat' constructor)
  refine Eq.trans ?_ ((((crossWeb_triangle v).trans (PlanarWebCategory.DiagEq.of_eq
    (crossWeb_triangle v).mem_right ?_)).mk_eq).trans
      ((Hom₂.mk_add (Submodule.smul_mem _ _ (add_mem (add_mem h₁ h₂) h₃))
          (Submodule.smul_mem _ _ h₄)).trans
        (congrArg₂ (· + ·)
          ((Hom₂.mk_smul _ (add_mem (add_mem h₁ h₂) h₃)).trans (congrArg _
            ((Hom₂.mk_add (add_mem h₁ h₂) h₃).trans
              (congrArg (· + _) (Hom₂.mk_add h₁ h₂)))))
          (Hom₂.mk_smul _ h₄))))
  · exact Hom₂.mk_congr (by
      simp [expand, expandPiece, triangleFaceLayers, cornerVertex, cornerOuter, face, side, layer,
        whisk_whisk, map_mul, mul_assoc])
  · rw [show 3 * qInt v 2 ^ 2 + loopValue v = (((v ^ (4 : ℤ) : Kˣ) : K) + 4 * ((v ^ (2 : ℤ) : Kˣ) : K) + 6 +
            4 * ((v ^ (-2 : ℤ) : Kˣ) : K) + ((v ^ (-4 : ℤ) : Kˣ) : K)) by rw [hB, loopValue]; ring, hB]
    simp [expand, expandPiece, layerProd, aLayers, layer, mul_assoc]

/-- At `q = 1` a tetravalent vertex and the pairing of its legs are independent. -/
theorem cross_independent (a b : ℤ)
    (h : a • (expandClass (1 : ℤˣ) (Quot.mk _ (⟨[([], .vertex none, [])], by repeat' constructor⟩ :
            extendedSignature.Web [] [single, single, single, single])) :
              (⟨[]⟩ : Spider (1 : ℤˣ)) ⟶ ⟨[single, single, single, single]⟩) +
        b • (expandClass (1 : ℤˣ) (Quot.mk _ (⟨[([], .cup single, []),
            ([single, single], .cup single, [])], by repeat' constructor⟩ :
              extendedSignature.Web [] [single, single, single, single])) :
              (⟨[]⟩ : Spider (1 : ℤˣ)) ⟶ ⟨[single, single, single, single]⟩) = 0) :
    a = 0 ∧ b = 0 := by
  have hX := expand_mem (K := ℤ) (show extendedSignature.IsWeb []
    [single, single, single, single] [([], .vertex none, [])] by repeat' constructor)
  have hA := expand_mem (K := ℤ) (show extendedSignature.IsWeb []
    [single, single, single, single] [([], .cup single, []), ([single, single], .cup single, [])] by
      repeat' constructor)
  have := PlanarWebCategory.stateOp_eq_of_homMk_eq classicalModel
    (fun _ _ _ hρ _ _ hs => classical_vanishes hρ hs) (hn := zero_mem _)
    (((Hom₂.mk_add (Submodule.smul_mem _ a hX) (Submodule.smul_mem _ b hA)).trans
      ((congrArg₂ (· + ·) (Hom₂.mk_smul a hX) (Hom₂.mk_smul b hA)).trans h)).trans
        Hom₂.mk_zero.symm) (σ := ([] : List (Fin 5))) List.Forall₂.nil
  have e : ∀ w ∈ [[0, 1, 2, 3], [0, 3, 0, 3]],
      (stateOp classicalModel.loc (layerProd ℤ hLayers) (Finsupp.single [] 1) w =
        if w = [0, 1, 2, 3] then 2 else 1) ∧
      (stateOp classicalModel.loc (layerProd ℤ aLayers) (Finsupp.single [] 1) w =
        if w = [0, 1, 2, 3] then 0 else 1) := by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> constructor <;>
      rw [show classicalModel.loc = StateSum.locOf classicalValue from rfl, layerProd,
        StateSum.stateOp_prod, StateSum.toFinsupp_apply] <;> decide
  have e₁ := DFunLike.congr_fun this [0, 1, 2, 3]
  have e₂ := DFunLike.congr_fun this [0, 3, 0, 3]
  rw [show expand ℤ [([], .vertex none, [])] = layerProd ℤ hLayers - layerProd ℤ aLayers from
      expand_cross,
    show expand ℤ [([], .cup single, []), ([single, single], .cup single, [])] =
      layerProd ℤ aLayers by simp [expand, expandPiece, layerProd, aLayers, layer]] at e₁ e₂
  simp [map_add, map_sub, (e [0, 1, 2, 3] (by simp)).1, (e [0, 1, 2, 3] (by simp)).2] at e₁
  simp [map_add, map_sub, (e [0, 3, 0, 3] (by simp)).1, (e [0, 3, 0, 3] (by simp)).2] at e₂
  exact ⟨by omega, by omega⟩

/-- At `q = 1` a capped tetravalent vertex is four times an arc, and no non-zero integer kills
the arc. -/
theorem cross_capped_one :
    (expandClass (1 : ℤˣ) (Quot.mk _ (⟨_, monogonLayers_isWeb true⟩ :
        extendedSignature.Web [] (cornerOuter true))) :
          (⟨[]⟩ : Spider (1 : ℤˣ)) ⟶ ⟨[single, single]⟩) =
      (4 : ℤ) • (expandClass (1 : ℤˣ) (Quot.mk _ (⟨[([], .cup single, [])], by repeat' constructor⟩ :
          extendedSignature.Web [] [single, single])) :
            (⟨[]⟩ : Spider (1 : ℤˣ)) ⟶ ⟨[single, single]⟩) ∧
      ∀ n : ℤ, n • (expandClass (1 : ℤˣ) (Quot.mk _ (⟨[([], .cup single, [])],
          by repeat' constructor⟩ : extendedSignature.Web [] [single, single])) :
            (⟨[]⟩ : Spider (1 : ℤˣ)) ⟶ ⟨[single, single]⟩) = 0 → n = 0 := by
  refine ⟨(cross_capped (1 : ℤˣ)).trans (congrArg (· • _) (by norm_num)), fun n h => ?_⟩
  have hA := expand_mem (K := ℤ) (show extendedSignature.IsWeb []
    [single, single] [([], .cup single, [])] by repeat' constructor)
  have := PlanarWebCategory.stateOp_eq_of_homMk_eq classicalModel
    (fun _ _ _ hρ _ _ hs => classical_vanishes hρ hs) (hn := zero_mem _)
    (((Hom₂.mk_smul n hA).trans h).trans Hom₂.mk_zero.symm)
    (σ := ([] : List (Fin 5))) List.Forall₂.nil
  have e : stateOp classicalModel.loc (layerProd ℤ [([], .cup single, [])])
      (Finsupp.single [] 1) [0, 3] = -1 := by
    rw [show classicalModel.loc = StateSum.locOf classicalValue from rfl, layerProd,
      StateSum.stateOp_prod, StateSum.toFinsupp_apply]
    decide
  have e' := DFunLike.congr_fun this [0, 3]
  rw [show expand ℤ [([], .cup single, [])] = layerProd ℤ [([], .cup single, [])] by
    simp [expand, expandPiece, layerProd, layer]] at e'
  simpa [e] using e'

/-- With the source's orientation of `H - A`, a basis web of a tetravalent vertex with two
neighbouring legs joined is `q² + q + q⁻¹ + q⁻²` times the basis web of an arc, in the source's
`q = v ^ 2`; the other orientation would give the negative. -/
theorem basisWeb_cross_capped
    (hcap : layer K [] (.cap single) [single, single] ∈
      webSpan K (S := signature) [single, single, single, single] [single, single]) :
    ∃ (hx : IsNonElliptic (Quot.mk _ (⟨[([], .vertex none, [])], by repeat' constructor⟩ :
        extendedSignature.Web [] [single, single, single, single])))
      (hu : IsNonElliptic (Quot.mk _ (⟨[([], .cup single, [])], by repeat' constructor⟩ :
        extendedSignature.Web [] [single, single]))),
      basisWeb v ⟨_, hx⟩ ≫
          (PlanarWebCategory.homMk (layer K [] (.cap single) [single, single]) hcap :
            (⟨[single, single, single, single]⟩ : Spider v) ⟶ ⟨[single, single]⟩) =
        (((v ^ (4 : ℤ) : Kˣ) : K) + ((v ^ (2 : ℤ) : Kˣ) : K) + ((v ^ (-2 : ℤ) : Kˣ) : K) +
            ((v ^ (-4 : ℤ) : Kˣ) : K)) • basisWeb v ⟨_, hu⟩ := by
  refine ⟨cross_isNonElliptic, isNonElliptic_of_small _ (by decide) (o := [0, 0])
    (by rw [parityValue_apply]; decide), ?_⟩
  refine Eq.trans ?_ (cross_capped v)
  refine (Hom₂.comp_mk _ hcap).trans (Hom₂.mk_congr ?_)
  simp [expand, expandPiece, monogonLayers, cornerVertex, cornerOuter, layer]

/-- At `q = 1` a basis web of a tetravalent vertex with two neighbouring legs joined is plus four
times the basis web of an arc, and no non-zero integer kills the arc, so the sign is determined. -/
theorem basisWeb_cross_capped_one
    (hcap : layer ℤ [] (.cap single) [single, single] ∈
      webSpan ℤ (S := signature) [single, single, single, single] [single, single]) :
    ∃ (hx : IsNonElliptic (Quot.mk _ (⟨[([], .vertex none, [])], by repeat' constructor⟩ :
        extendedSignature.Web [] [single, single, single, single])))
      (hu : IsNonElliptic (Quot.mk _ (⟨[([], .cup single, [])], by repeat' constructor⟩ :
        extendedSignature.Web [] [single, single]))),
      basisWeb (1 : ℤˣ) ⟨_, hx⟩ ≫
          (PlanarWebCategory.homMk (layer ℤ [] (.cap single) [single, single]) hcap :
            (⟨[single, single, single, single]⟩ : Spider (1 : ℤˣ)) ⟶ ⟨[single, single]⟩) =
        (4 : ℤ) • basisWeb (1 : ℤˣ) ⟨_, hu⟩ ∧
      ∀ n : ℤ, n • basisWeb (1 : ℤˣ) ⟨_, hu⟩ = 0 → n = 0 := by
  obtain ⟨hx, hu, h⟩ := basisWeb_cross_capped (1 : ℤˣ) hcap
  exact ⟨hx, hu, h.trans (congrArg (· • _) (by norm_num)), cross_capped_one.2⟩

/-- The source's relation of two tetravalent vertices in terms of basis webs: it is
`-(q + 2 + q⁻¹)` times the vertex less `q² + 2q + 2 + 2q⁻¹ + q⁻²` times the two arcs, in the
source's `q = v ^ 2`. -/
theorem basisWeb_cross_bigon :
    ∃ (hx : IsNonElliptic (Quot.mk _ (⟨[([], .vertex none, [])], by repeat' constructor⟩ :
        extendedSignature.Web [] [single, single, single, single])))
      (ha : IsNonElliptic (Quot.mk _ (⟨[([], .cup single, []), ([single, single], .cup single, [])],
        by repeat' constructor⟩ : extendedSignature.Web [] [single, single, single, single]))),
      (expandClass v (Quot.mk _ (⟨_, bigonFaceLayers_isWeb true true⟩ :
          extendedSignature.Web [] (cornerOuter true ++ cornerOuter true))) :
            (⟨[]⟩ : Spider v) ⟶ ⟨[single, single, single, single]⟩) =
        (-(((v ^ (2 : ℤ) : Kˣ) : K) + 2 + ((v ^ (-2 : ℤ) : Kˣ) : K))) • basisWeb v ⟨_, hx⟩ -
          (((v ^ (4 : ℤ) : Kˣ) : K) + 2 * ((v ^ (2 : ℤ) : Kˣ) : K) + 2 +
              2 * ((v ^ (-2 : ℤ) : Kˣ) : K) + ((v ^ (-4 : ℤ) : Kˣ) : K)) • basisWeb v ⟨_, ha⟩ :=
  ⟨cross_isNonElliptic, isNonElliptic_of_small _ (by decide) (o := [0, 0, 0, 0])
    (by rw [parityValue_apply]; decide), cross_bigon v⟩

/-- The fourth shape of the drawings is read as the tetravalent vertex, the double edge less the
two arcs. -/
theorem expandClass_shape :
    (expandClass v (Quot.mk _ (⟨[([], .vertex none, [])], by repeat' constructor⟩ :
      extendedSignature.Web [] [single, single, single, single])) :
        (⟨[]⟩ : Spider v) ⟶ ⟨[single, single, single, single]⟩) = tetravalentVertex v :=
  Hom₂.mk_congr (expand_cross (K := K))

/-- The tetravalent vertex is invariant under rotation. -/
theorem tetravalentVertex_rotated
    (h : rotated K (crossWeb K) ∈ webSpan K (S := signature) [] [single, single, single, single]) :
    (PlanarWebCategory.homMk (rotated K (crossWeb K)) h :
      (⟨[]⟩ : Spider v) ⟶ ⟨[single, single, single, single]⟩) = tetravalentVertex v :=
  Hom₂.mk_eq_mk_iff.2 (mem_ideal_of_mem (R := PlanarWebCategory.allRelations (relations v))
    (Or.inr Relation.flip) (sub_mem h (expandPiece_mem (K := K) (.vertex none))))

/-- At `q = 1` the tetravalent vertex with its first two legs joined is four times an arc, and no
non-zero integer kills the arc. -/
theorem tetravalentVertex_capped_one
    (hcap : layer ℤ [] (.cap single) [single, single] ∈
      webSpan ℤ (S := signature) [single, single, single, single] [single, single])
    (hcup : layer ℤ [] (.cup single) [] ∈ webSpan ℤ (S := signature) [] [single, single]) :
    tetravalentVertex (1 : ℤˣ) ≫
        (PlanarWebCategory.homMk (layer ℤ [] (.cap single) [single, single]) hcap :
          (⟨[single, single, single, single]⟩ : Spider (1 : ℤˣ)) ⟶ ⟨[single, single]⟩) =
      (4 : ℤ) • (PlanarWebCategory.homMk (layer ℤ [] (.cup single) []) hcup :
          (⟨[]⟩ : Spider (1 : ℤˣ)) ⟶ ⟨[single, single]⟩) ∧
      ∀ n : ℤ, n • (PlanarWebCategory.homMk (layer ℤ [] (.cup single) []) hcup :
          (⟨[]⟩ : Spider (1 : ℤˣ)) ⟶ ⟨[single, single]⟩) = 0 → n = 0 := by
  obtain ⟨h₁, h₂⟩ := cross_capped_one
  have e : (PlanarWebCategory.homMk (layer ℤ [] (.cup single) []) hcup :
      (⟨[]⟩ : Spider (1 : ℤˣ)) ⟶ ⟨[single, single]⟩) =
      expandClass (1 : ℤˣ) (Quot.mk _ (⟨[([], .cup single, [])], by repeat' constructor⟩ :
        extendedSignature.Web [] [single, single])) :=
    Hom₂.mk_congr (by simp [expand, expandPiece, layer])
  refine ⟨?_, fun n hn => h₂ n (by rw [← e]; exact hn)⟩
  rw [e, ← h₁]
  refine (Hom₂.comp_mk _ hcap).trans (Hom₂.mk_congr ?_)
  simp [expand, expandPiece, monogonLayers, cornerVertex, cornerOuter, layer]

end Skein.B2.Sanity
