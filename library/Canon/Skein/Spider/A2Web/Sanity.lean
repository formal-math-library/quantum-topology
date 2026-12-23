/-
Checks of non-elliptic A2 webs.
-/
import Canon.Skein.Spider.A2Web
import Canon.Skein.Spider.A2Spider.Sanity
import Canon.Lemmas.Skein.Spider.A2.Hexagon
import Canon.Lemmas.FurtherTheory.Skein.A2WebOperations
import Canon.Lemmas.Skein.Spider.A2.Invariant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Non-elliptic A2 webs: examples and basis webs

The empty web and a single vertex are non-elliptic, the loop, the bigon and the square are
elliptic, and the hexagon is non-elliptic.  There are six basis webs with ends `+++---` and eleven
with ends `+-+----`; the basis webs freely span their web space, so the loop can have no other
value than `[3]`.  Join and rotation take basis webs to basis webs, isotopic webs give one element
and different basis webs different ones, and stitching two tripods gives first the basis web `H`,
then `-[2]` times an arc, then `-[2][3]` times the empty web.
-/

namespace Skein.A2.Sanity

open CategoryTheory MonoidalCategory PresentedBicategory

open PlanarWebSignature QuantumGroup

variable {K : Type} [CommRing K] (v : Kˣ)

/-- Legs of A2 vertices: three. -/
theorem legs_length (e : signature.Vertex) : (signature.legs e).length ∈ [1, 2, 3, 4] := by
  simp

/-- The parity state sum of a loop is even. -/
theorem loop_even (e : ℤˣ) (τ o : List (Fin 2)) (h : τ.length = 0) :
    Even (parityValue (loopLayers e) τ o) := by
  obtain rfl := List.length_eq_zero_iff.1 h
  rw [parityValue_apply]
  simp only [loopLayers, List.map_cons, List.map_nil, shapeLayer, Piece.shape]
  by_cases ho : o = []
  · subst ho; decide
  · simp [StateSum.evalLayers, Shape.value, StateSum.coeffOf, Ne.symm ho]

/-- The empty web is non-elliptic. -/
theorem empty_isNonElliptic :
    IsNonElliptic (Quot.mk _ (⟨[], rfl⟩ : signature.Web [] [])) := by
  intro d hd e
  have hi : Isotopic d (⟨[], rfl⟩ : signature.Web [] []) := Quot.eqvGen_exact hd
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · refine not_contains_of_even legs_length (σ := []) (o := []) rfl ?_ (fun τ o' hτ => loop_even _ τ o' (by simpa using hτ)) h
    rw [hi.parityValue_eq legs_length rfl, parityValue_apply]
    decide
  · have := h.vertexCount_le
    rw [hi.vertexCount_eq] at this
    simp [vertexCount, bigon, bigonLayers, Piece.vertexNumber] at this
  · have := h.vertexCount_le
    rw [hi.vertexCount_eq] at this
    simp [vertexCount, square, squareLayers, Piece.vertexNumber] at this

/-- A single source, and a single sink, is non-elliptic. -/
theorem vertex_isNonElliptic (e : ℤˣ) :
    IsNonElliptic (Quot.mk _
      (⟨[([], .vertex e, [])], by repeat' constructor⟩ : signature.Web [] [e, e, e])) := by
  intro d hd e'
  have hi := Quot.eqvGen_exact hd
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · refine not_contains_of_even legs_length (σ := []) (o := [0, 0, 0]) rfl ?_ (fun τ o' hτ => loop_even _ τ o' (by simpa using hτ)) h
    rw [Isotopic.parityValue_eq legs_length hi rfl, parityValue_apply]
    rcases Int.units_eq_one_or e with rfl | rfl <;> decide
  · have := h.vertexCount_le
    rw [Isotopic.vertexCount_eq hi] at this
    simp [vertexCount, bigon, bigonLayers, Piece.vertexNumber] at this
  · have := h.vertexCount_le
    rw [Isotopic.vertexCount_eq hi] at this
    simp [vertexCount, square, squareLayers, Piece.vertexNumber] at this

/-- A web contains itself. -/
theorem contains_self {s t : List signature.Colour} (d : signature.Web s t) : Contains d d := by
  have hw : whiskLayers [] [] d.1 = d.1 := by simp [whiskLayers]
  refine ⟨[], [], [], [], d, ?_, ?_, ?_, Relation.EqvGen.refl d⟩
  · simp [isDiag_nil_iff]
  · simp [isDiag_nil_iff]
  · simp [hw]

/-- A loop, a bigon and a square, of either orientation, are elliptic. -/
theorem not_isNonElliptic (e : ℤˣ) :
    ¬ IsNonElliptic (Quot.mk _ (loop e)) ∧ ¬ IsNonElliptic (Quot.mk _ (bigon e)) ∧
      ¬ IsNonElliptic (Quot.mk _ (square e)) :=
  ⟨fun h => (h _ rfl e).1 (contains_self _), fun h => (h _ rfl e).2.1 (contains_self _),
    fun h => (h _ rfl e).2.2 (contains_self _)⟩

/-- The signs are the two orientations, and the two vertices have three equal legs. -/
theorem signature_values : signature.dual 1 = -1 ∧ signature.legs 1 = [1, 1, 1] ∧
    signature.legs (-1) = [-1, -1, -1] := by
  decide

/-- The basis web of the empty word is the identity. -/
theorem basisWeb_empty :
    ∀ h : IsNonElliptic (Quot.mk _ (⟨[], rfl⟩ : signature.Web [] [])),
      basisWeb v ⟨Quot.mk _ ⟨[], rfl⟩, h⟩ = 𝟙 (⟨[]⟩ : Spider v) :=
  fun _ => Hom₂.mk_congr (by simp [layerProd])

/-- The basis web of the tripod is the vertex. -/
theorem basisWeb_vertex (e : ℤˣ)
    (h : IsNonElliptic (Quot.mk _
      (⟨[([], .vertex e, [])], by repeat' constructor⟩ : signature.Web [] [e, e, e]))) :
    basisWeb v ⟨_, h⟩ = PlanarWebCategory.vertex (relations v) e := by
  rw [PlanarWebCategory.vertex, PlanarWebCategory.eqToHom_eq_homMk]
  exact Hom₂.mk_congr (by simp [layerProd, layer])

/-- The hexagon: six vertices joined in a ring, with legs of alternating signs. -/
def hexagon (e : ℤˣ) : signature.Web [] [e, -e, e, -e, e, -e] :=
  ⟨[([], .vertex e, []), ([e, e, e], .vertex (-e), []), ([e, e], .cap e, [-e, -e]),
      ([e, e], .vertex (-e), [-e, -e]), ([e], .cap e, [-e, -e, -e, -e]),
      ([e, -e, -e], .vertex e, [-e, -e]), ([e, -e], .cap (-e), [e, e, -e, -e]),
      ([e, -e, e, e], .vertex (-e), [-e, -e]), ([e, -e, e], .cap e, [-e, -e, -e, -e]),
      ([e, -e, e, -e, -e], .vertex e, [-e, -e]), ([e, -e, e, -e], .cap (-e), [e, e, -e, -e]),
      ([e, -e, e, -e, e], .cap e, [-e])],
    by rcases Int.units_eq_one_or e with rfl | rfl <;> (repeat' constructor)⟩

/-- The hexagon is non-elliptic, so fewer than six sides is the exact bound. -/
theorem hexagon_isNonElliptic (e : ℤˣ) : IsNonElliptic (Quot.mk _ (hexagon e)) :=
  Hexagon.hexagon_isNonElliptic e

/-- A loop between two strands is elliptic. -/
theorem loop_between_elliptic :
    ¬ IsNonElliptic (Quot.mk _ (⟨whiskLayers [1] [-1] (loopLayers 1), by repeat' constructor⟩ :
      signature.Web [1, -1] [1, -1])) := fun h =>
  (h _ rfl 1).1 ⟨[1], [-1], [], [], _, by repeat' constructor, by repeat' constructor, rfl,
    Relation.EqvGen.refl _⟩

/-- A bigon above a vertex is elliptic. -/
theorem bigon_above_vertex_elliptic :
    ¬ IsNonElliptic (Quot.mk _ (⟨([], .vertex 1, []) :: whiskLayers [] [1, 1] (bigonLayers 1),
      by repeat' constructor⟩ : signature.Web [] [1, 1, 1])) := fun h =>
  (h _ rfl 1).2.1 ⟨[], [1, 1], [([], .vertex 1, [])], [], _, by repeat' constructor,
    by repeat' constructor, rfl, Relation.EqvGen.refl _⟩

open FurtherTheory.A2Web

/-- Join: two basis webs side by side are a basis web, and its element is their tensor product. -/
theorem basisWeb_join {s s' : List signature.Colour} (d : signature.Web [] s)
    (d' : signature.Web [] s') (h : IsNonElliptic (Quot.mk _ d))
    (h' : IsNonElliptic (Quot.mk _ d')) :
    basisWeb v ⟨Quot.mk _ (joinWeb d d'), isNonElliptic_join h h'⟩ =
      (λ_ (𝟙_ (Spider v))).inv ≫
        MonoidalCategory.tensorHom (basisWeb v ⟨_, h⟩) (basisWeb v ⟨_, h'⟩) := by
  change _ = (eqToIso (congrArg PlanarWebCategory.mk (List.nil_append
    ([] : List signature.Colour)))).inv ≫ _
  rw [eqToIso.inv, PlanarWebCategory.eqToHom_eq_homMk]
  exact Hom₂.mk_congr (by simp [joinWeb, layerProd, whiskLayers, whisk_prod])

/-- Rotation: a basis web with its first end bent over to the last place is a basis web, and its
element is the element of the web with that end bent by a cup and a cap of the spider. -/
theorem basisWeb_rotate {x : ℤˣ} {t : List signature.Colour} (d : signature.Web [] (x :: t))
    (h : IsNonElliptic (Quot.mk _ d)) :
    basisWeb v ⟨Quot.mk _ (rotateWeb d), isNonElliptic_rotate h⟩ =
      PlanarWebCategory.cup (relations v) (-x) ≫
        eqToHom (congrArg PlanarWebCategory.mk
          (show [-x, - -x] = [-x] ++ ([] ++ [x]) by simp)) ≫
        (⟨[-x]⟩ : Spider v) ◁ (basisWeb v ⟨_, h⟩ ▷ (⟨[x]⟩ : Spider v)) ≫
        eqToHom (congrArg PlanarWebCategory.mk
          (show [-x] ++ ((x :: t) ++ [x]) = [-x, - -x] ++ (t ++ [x]) by simp)) ≫
        PlanarWebCategory.cap (relations v) (-x) ▷ (⟨t ++ [x]⟩ : Spider v) := by
  rw [PlanarWebCategory.eqToHom_eq_homMk, PlanarWebCategory.eqToHom_eq_homMk]
  exact Hom₂.mk_congr (by
    simp [rotateWeb, layerProd, layer, whiskLayers, whisk_ι, map_list_prod, Function.comp_def])

/-- Isotopy: a rotated tripod is isotopic to the tripod, so it is the same basis web and gives
the same element. -/
theorem basisWeb_rotate_tripod (e : ℤˣ) :
    basisWeb v (s := [e, e, e])
        ⟨Quot.mk _ (rotateWeb (tripod e)), isNonElliptic_rotate (isNonElliptic_tripod e)⟩ =
      basisWeb v ⟨_, isNonElliptic_tripod e⟩ := by
  refine congrArg (basisWeb v) (Subtype.ext (Quot.sound ?_))
  exact ⟨[], [], [], [e, e, e], (rotateWeb (tripod e)).1, (tripod e).1, [], [],
    IsotopyMove.turn (S := signature) e e [e, e] rfl, (rotateWeb (tripod e)).2, (tripod e).2,
    isDiag_nil_iff.2 rfl, isDiag_nil_iff.2 rfl, by simp [whiskLayers], by simp [whiskLayers]⟩

/-- Stitch: the arc closed up is `[3]` times the empty basis web. -/
theorem basisWeb_arc_stitch (e : ℤˣ) :
    basisWeb v ⟨_, isNonElliptic_arc e⟩ ≫ PlanarWebCategory.cap (relations v) e =
      qInt v 3 • basisWeb v ⟨_, empty_isNonElliptic⟩ := by
  rw [basisWeb_empty v empty_isNonElliptic, ← loop_value v e]
  exact congrArg (· ≫ PlanarWebCategory.cap (relations v) e) (Hom₂.mk_congr
    (by simp [FurtherTheory.A2Web.arc, layerProd, layer]))

/-- Stitch: one stitch between two joined tripods gives the basis web `H`. -/
theorem basisWeb_tripods_stitch (e : ℤˣ) :
    basisWeb v ⟨_, isNonElliptic_join (isNonElliptic_tripod e) (isNonElliptic_tripod (-e))⟩ ≫
        (⟨[e, e]⟩ : Spider v) ◁ (PlanarWebCategory.cap (relations v) e ▷
          (⟨[-e, -e]⟩ : Spider v)) =
      basisWeb v ⟨_, isNonElliptic_stitchedOnce e⟩ :=
  (Hom₂.comp_mk _ _).trans (Hom₂.mk_congr (by
    simp [joinWeb, tripod, stitchedOnce, layerProd, layer, whiskLayers, whisk_ι, mul_assoc]))

/-- Stitch: two stitches between two tripods make a bigon, so the web is elliptic. -/
theorem stitchedTwice_elliptic (e : ℤˣ) : ¬ IsNonElliptic (Quot.mk _ (stitchedTwice e)) :=
  fun h => (h _ rfl e).2.1 (contains_bigon_stitchedTwice e)

/-- Stitch: `H` with its middle ends stitched is `-[2]` times the arc. -/
theorem basisWeb_stitchedOnce_stitch (e : ℤˣ) :
    basisWeb v ⟨_, isNonElliptic_stitchedOnce e⟩ ≫
        (⟨[e]⟩ : Spider v) ◁ (PlanarWebCategory.cap (relations v) e ▷ (⟨[-e]⟩ : Spider v)) =
      (-qInt v 2) • basisWeb v ⟨_, isNonElliptic_arc e⟩ := by
  have hm : (stitchedTwice e).1 = (stitchedOnce e).1 ++ [([e], .cap e, [-e])] := by
    simp [stitchedOnce, stitchedTwice]
  have h₀ : basisWeb v ⟨_, isNonElliptic_stitchedOnce e⟩ ≫
        (⟨[e]⟩ : Spider v) ◁ (PlanarWebCategory.cap (relations v) e ▷ (⟨[-e]⟩ : Spider v)) =
      PlanarWebCategory.ofWebClass (s := (⟨[]⟩ : Spider v)) (t := ⟨[e, -e]⟩)
        (Quot.mk _ (stitchedTwice e)) :=
    (Hom₂.comp_mk _ _).trans (Hom₂.mk_congr (by
      simp [hm, layerProd, layer, whisk_ι]))
  let bent : signature.Web [] [e, -e] :=
    ⟨([], .cup e, []) :: whiskLayers [] [-e] (bigonLayers e), by
      have h : signature.IsWeb ([] ++ [e] ++ [-e]) ([] ++ [e] ++ [-e])
          (whiskLayers [] [-e] (bigonLayers e)) := IsDiag.whisk _ _ (bigonLayers_isWeb e)
      exact isDiag_cons_iff.2 ⟨rfl, rfl, rfl, by simpa [Piece.cod] using h⟩⟩
  have hiso : Isotopic (stitchedTwice e) bent := by
    refine Skein.A2Layers.isotopic_iff_iso.2 ?_
    have := iso_stitched_twice (Skein.A2Layers.upOf e)
    simpa [bent, stitchedTwice, Skein.A2Layers.strip, Skein.A2Layers.stripPiece, whiskLayers,
      bigonLayers, Skein.A2Layers.bigonTop] using this
  rw [h₀]
  refine (PlanarWebCategory.homMk_eq_of_isotopic (s := (⟨[]⟩ : Spider v)) (t := ⟨[e, -e]⟩)
    hiso).trans ?_
  have hb : PlanarWebCategory.DiagEq (relations v) [e] [e] (layerProd K (bigonLayers e))
      ((-qInt v 2) • 1) :=
    PlanarWebCategory.diagEq_of_rel
      (by simpa [relations] using Relation.bigon (v := v) e)
      (prod_mem_cells (bigonLayers_isWeb e)) (Submodule.smul_mem _ _ (one_mem_cells () _))
  have harc : layer K [] (.cup e) [] ∈ webSpan K (S := signature) [] [e, -e] :=
    ι_mem_cells ⟨rfl, rfl, rfl, rfl⟩
  have h₁ := (PlanarWebCategory.DiagEq.refl (rel := relations v) harc).mul (hb.whisk [] [-e])
  refine (PlanarWebCategory.homMk_congr ?_).trans (h₁.mk_eq.trans ?_)
  · simp [bent, layerProd, layer, whiskLayers, whisk_prod]
  · refine (PlanarWebCategory.homMk_congr (n := (-qInt v 2) • layerProd K (arc e).1)
      (hn := Submodule.smul_mem _ _ (prod_mem_cells (arc e).2)) ?_).trans (Hom₂.mk_smul _ _)
    simp [FurtherTheory.A2Web.arc, layerProd, layer]

/-- Whether a weight path is returning is decided step by step. -/
@[instance_reducible]
def fitsDecidable : ∀ (w : ℤ × ℤ) (π : List A2Layers.End) (t : ℤ × ℤ),
    Decidable (A2Layers.Fits w π t)
  | w, [], t => decidable_of_iff (w = t) Iff.rfl
  | w, e :: π, t =>
    @instDecidableAnd _ _ (decidable_of_iff
      (0 ≤ (w + A2Layers.weight e).1 ∧ 0 ≤ (w + A2Layers.weight e).2) Iff.rfl)
      (fitsDecidable _ π t)

attribute [local instance] fitsDecidable

/-- All states on a word of directions. -/
def statesOn : List Bool → List (List A2Layers.End)
  | [] => [[]]
  | x :: w => (statesOn w).flatMap fun σ => (List.finRange 3).map fun a => (x, a) :: σ

/-- The states on a word are the paths with its letters. -/
theorem mem_statesOn : ∀ {w : List Bool} {σ : List A2Layers.End},
    σ ∈ statesOn w ↔ A2Layers.letters σ = w
  | [], σ => by simp [statesOn]
  | x :: w, [] => by simp [statesOn]
  | x :: w, (y, a) :: σ => by simp [statesOn, mem_statesOn (w := w)]; tauto

/-- The number of returning weight paths on a sign word. -/
def pathCount (s : List signature.Colour) : ℕ :=
  ((statesOn (A2Layers.ups s)).filter fun π => decide (A2Layers.Fits 0 π 0)).toFinset.card

/-- There are as many basis webs as returning weight paths. -/
theorem card_basisWeb (s : List signature.Colour) :
    Nat.card {c : signature.WebClass [] s // IsNonElliptic c} = pathCount s := by
  rw [Nat.card_congr (Equiv.ofBijective _ (A2Layers.pathOf_bijective (s := s))), pathCount,
    ← Nat.card_eq_finsetCard]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun π => ?_)
  simp [mem_statesOn]

/-- The example of the source: six basis webs have the ends `+++---`, and as many the ends of the
rotated string and of the dual string. -/
theorem card_basisWeb_six :
    Nat.card {c : signature.WebClass [] ([1, 1, 1, -1, -1, -1] : List ℤˣ) // IsNonElliptic c} = 6 ∧
      Nat.card {c : signature.WebClass [] ([1, 1, -1, -1, -1, 1] : List ℤˣ) //
        IsNonElliptic c} = 6 ∧
      Nat.card {c : signature.WebClass [] ([1, 1, 1, -1, -1, -1] : List ℤˣ) //
        IsNonElliptic c} =
      Nat.card {c : signature.WebClass [] (([1, 1, 1, -1, -1, -1] : List ℤˣ).reverse.map (-·)) //
        IsNonElliptic c} := by
  refine ⟨?_, ?_, ?_⟩ <;> erw [card_basisWeb] <;> decide +kernel

/-- Eleven basis webs have the ends `+-+----` of the second example of the source, none has the
ends `++`, and two those of the square. -/
theorem card_basisWeb_seven :
    Nat.card {c : signature.WebClass [] ([1, -1, 1, -1, -1, -1, -1] : List ℤˣ) //
        IsNonElliptic c} = 11 ∧
      Nat.card {c : signature.WebClass [] ([1, 1] : List ℤˣ) // IsNonElliptic c} = 0 ∧
      Nat.card {c : signature.WebClass [] ([1, -1, 1, -1] : List ℤˣ) // IsNonElliptic c} = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> erw [card_basisWeb] <;> decide +kernel

/-- The order of reading: reversing the two sign strings of the source does not change the number
of basis webs. -/
theorem card_basisWeb_reverse :
    Nat.card {c : signature.WebClass [] ([1, 1, 1, -1, -1, -1] : List ℤˣ).reverse //
        IsNonElliptic c} = 6 ∧
      Nat.card {c : signature.WebClass [] ([1, -1, 1, -1, -1, -1, -1] : List ℤˣ).reverse //
        IsNonElliptic c} = 11 := by
  refine ⟨?_, ?_⟩ <;> erw [card_basisWeb] <;> decide +kernel

section Field

variable {F : Type} [Field F] (q : Fˣ)

/-- The web space of a word is the space of formal combinations of its basis webs: every element is
one such combination. -/
theorem basisWeb_formalCombinations (s : List signature.Colour) :
    Function.Bijective (Finsupp.linearCombination F (basisWeb q (s := s))) :=
  ⟨(A2Layers.linearIndependent_basisWeb q s),
    LinearMap.range_eq_top.1 (by
      rw [Finsupp.range_linearCombination, A2Layers.span_basisWeb q s])⟩

/-- The dimension of a web space is the number of its basis webs. -/
theorem finrank_webSpace (s : List signature.Colour) :
    Module.finrank F ((⟨[]⟩ : Spider q) ⟶ ⟨s⟩) =
      Nat.card {c : signature.WebClass [] s // IsNonElliptic c} := by
  cases nonempty_fintype {c : signature.WebClass [] s // IsNonElliptic c}
  rw [Nat.card_eq_fintype_card, ← finrank_top F, ← A2Layers.span_basisWeb q s]
  exact finrank_span_eq_card (A2Layers.linearIndependent_basisWeb q s)

/-- Different basis webs give different elements. -/
theorem basisWeb_injective (s : List signature.Colour) :
    Function.Injective (basisWeb q (s := s)) :=
  (A2Layers.linearIndependent_basisWeb q s).injective

/-- Isotopy classes are counted once: six elements of the web space of `+++---` are basis webs. -/
theorem card_range_basisWeb_six :
    Nat.card (Set.range (basisWeb q (s := ([1, 1, 1, -1, -1, -1] : List ℤˣ)))) = 6 := by
  rw [← Nat.card_congr (Equiv.ofInjective _ (basisWeb_injective q _))]
  exact card_basisWeb_six.1

/-- The empty web is not zero. -/
theorem id_ne_zero : 𝟙 (⟨[]⟩ : Spider q) ≠ 0 := by
  rw [← basisWeb_empty q empty_isNonElliptic]
  exact (A2Layers.linearIndependent_basisWeb q []).ne_zero _

/-- A loop is a multiple of the empty web only by `[3] = q² + 1 + q⁻²`. -/
theorem loop_scalar (c : F) (e : ℤˣ)
    (h : (PlanarWebCategory.homMk (layerProd F (loopLayers e))
        (prod_mem_cells (loopLayers_isWeb e)) : (⟨[]⟩ : Spider q) ⟶ ⟨[]⟩) =
      c • 𝟙 (⟨[]⟩ : Spider q)) :
    c = qInt q 3 := by
  refine (smul_left_injective F (id_ne_zero q) ?_).symm
  refine (loop_value q e).symm.trans (Eq.trans ?_ h)
  exact (Hom₂.comp_mk _ _).trans (Hom₂.mk_congr (by simp [loopLayers, layerProd, layer]))

/-- The web space of `+++---` has dimension six, and that of `++` is zero. -/
theorem finrank_webSpace_six :
    Module.finrank F ((⟨[]⟩ : Spider q) ⟶ ⟨([1, 1, 1, -1, -1, -1] : List ℤˣ)⟩) = 6 ∧
      Module.finrank F ((⟨[]⟩ : Spider q) ⟶ ⟨([1, 1] : List ℤˣ)⟩) = 0 := by
  rw [finrank_webSpace, finrank_webSpace]
  exact ⟨card_basisWeb_six.1, card_basisWeb_seven.2.1⟩

end Field

/-- Over `ℚ` at `v = 2` the six basis webs with ends `+++---` have six different elements. -/
theorem card_range_basisWeb_six_two :
    Nat.card (Set.range (basisWeb (Units.mk0 (2 : ℚ) two_ne_zero)
      (s := ([1, 1, 1, -1, -1, -1] : List ℤˣ)))) = 6 :=
  card_range_basisWeb_six _

end Skein.A2.Sanity
