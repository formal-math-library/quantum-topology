/-
Tests for the images of ideal triangulations under mapping classes and for the modular groupoid.
-/
import Canon.Lemmas.Links2.Surface.TwoTriangles
import Canon.Published2.ModularGroupoid.Morphism
import Canon.FockGoncharov.HigherTeichmuller.Chart
import Canon.Surface.IdealTriangulation.Moves.Sanity
import Canon.Lemmas.QuantumTeichmuller.GraphSymmetry
import Canon.Lemmas.QuantumTeichmuller.ModularCurve

/-!
# Tests for the modular groupoid

* Images.  The images of `T` under the mapping class of `h` are the triangulations isotopic to the
  triangulation transported by `h` (`isImage_iff_isIsotopic_congr`), for the identity those isotopic
  to `T` (`isImage_one_iff`); for a surface with marked points this is the image of Fock and
  Goncharov (`isImage_mappedTriangulation`).  Only the mapping class matters
  (`isImage_of_isotopicB`).
* Pairs.  There are morphisms exactly if there are triangulations (`nonempty_morphism_iff`).  The
  class of a pair is not changed by a member of `G` (`mk_congr`); the identities are the classes of
  the pairs of isotopic triangulations (`exists_mk_self_iff`); the classes of the exchanged pairs
  are the inverses (`mk_swap`), and a morphism between triangulations of one type is a mapping class
  (`exists_mk_congr`).
* The groupoid.  Its objects are the triangulations up to mapping classes (`typeOf_eq_iff`), and its
  identities, composites and inverses are those of the source (`pairHom_self`, `pairHom_comp`,
  `inv_pairHom`).  When the action is free, the morphisms are all the classes of pairs
  (`bijective_val`), and the automorphisms of an object form the mapping class group
  (`exists_hom_end`).
* The lifted form.  On the Farey set of the surface the images are the images under the symmetries
  of the Farey set (`map_eq_of_isImage`), and equivalent pairs give the same morphism of
  `FareySet.modularGroupoid` (`isModularHom_of_mk_eq_mk`).
* Examples.  The half-twist of the sphere with three punctures exchanges two edges
  (`exists_isImage_relabel_swap`).  No homeomorphism carries one cut square to the other
  (`not_isImage_square_squareFlip`), so that their pair is no identity
  (`mk_square_squareFlip_ne`) but a flip from one object to another (`nonempty_flip`).  The relation
  depends on the group (`exists_mk_ne_mk_and_mk_eq_mk`).  The exchange of two triangles is an
  automorphism (`exists_nontrivial_hom`).
-/

namespace Published2.ModularGroupoid.MorphismSanity

open CategoryTheory Surface Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F F' F'' E : Type*}

/-! ### Images of triangulations -/

/-- Link with isotopy: the images of `T` under the mapping class of `h` are the triangulations
isotopic to the triangulation transported by `h`, with the same indices. -/
theorem isImage_iff_isIsotopic_congr (h : S ≃ₜ S) (T : IdealTriangulation S F E)
    (T' : IdealTriangulation S F' E) :
    IsImage h T T' ↔ (T.congr h).IsIsotopic T' (Equiv.refl E) := by
  constructor
  · rintro ⟨g, hg, he⟩
    refine ⟨h.symm.trans g, ?_, fun e => ?_⟩
    · have h1 := (Homeomorph.IsotopicB.refl h.symm).trans_homeomorph hg
      rwa [h.symm_trans_self] at h1
    · rw [congr_edgeSet, Set.image_image, Equiv.refl_apply, ← he e]
      exact Set.image_congr fun x _ => congrArg g (h.symm_apply_apply x)
  · rintro ⟨g, hg, he⟩
    refine ⟨h.trans g, (Homeomorph.IsotopicB.refl h).trans_homeomorph hg, fun e => ?_⟩
    refine Eq.trans ?_ (he e)
    rw [congr_edgeSet, Set.image_image]
    rfl

/-- The identity carries `T` to the triangulations isotopic to `T`. -/
theorem isImage_one_iff (T : IdealTriangulation S F E) (T' : IdealTriangulation S F' E) :
    IsImage 1 T T' ↔ T.IsIsotopic T' (Equiv.refl E) :=
  Iff.rfl

/-- Every triangulation has an image: the transported triangulation. -/
theorem isImage_congr (h : S ≃ₜ S) (T : IdealTriangulation S F E) : IsImage h T (T.congr h) :=
  ⟨h, Homeomorph.IsotopicB.refl h, fun e => (congr_edgeSet T h e).symm⟩

/-- On a surface with marked points the image of a triangulation under a homeomorphism preserving
the marked points is its image in the sense of Fock and Goncharov. -/
theorem isImage_mappedTriangulation {M : Type*} [TopologicalSpace M] {P : Finset M} (h : M ≃ₜ M)
    (hP : ∀ x, h x ∈ P ↔ x ∈ P) (T : IdealTriangulation ↥((P : Set M)ᶜ) F E) :
    IsImage (FockGoncharov.FramedLocalSystem.restrictHomeomorph h hP) T
      (FockGoncharov.mappedTriangulation h hP T) :=
  isImage_congr _ T

/-- Only the mapping class of the homeomorphism matters. -/
theorem isImage_of_isotopicB {h h' : S ≃ₜ S} (hh : h.IsotopicB h') {T : IdealTriangulation S F E}
    {T' : IdealTriangulation S F' E} (hT : IsImage h T T') : IsImage h' T T' := by
  obtain ⟨g, hg, he⟩ := hT
  exact ⟨g, hh.symm.trans hg, he⟩

/-- The image is determined up to isotopy. -/
theorem isIsotopic_of_isImage {h : S ≃ₜ S} {T : IdealTriangulation S F E}
    {T' : IdealTriangulation S F' E} {T'' : IdealTriangulation S F'' E} (hT' : IsImage h T T')
    (hT'' : IsImage h T T'') : T'.IsIsotopic T'' (Equiv.refl E) := by
  have h1 := hT'.symm.trans hT''
  rwa [mul_inv_cancel, isImage_one_iff] at h1

/-! ### Classes of pairs -/

section Pairs

variable {G : Subgroup (S ≃ₜ S)}

variable (G) in
/-- There is a morphism exactly if the surface has an ideal triangulation with faces indexed by `F`
and edges indexed by `E`. -/
theorem nonempty_morphism_iff : Nonempty (Morphism G F E) ↔ Nonempty (IdealTriangulation S F E) :=
  ⟨fun ⟨f⟩ => ⟨(Quotient.out f).1⟩, fun ⟨T⟩ => ⟨Quotient.mk _ (T, T)⟩⟩

/-- The class of a pair is not changed when a member of the group moves both triangulations. -/
theorem mk_congr {h : S ≃ₜ S} (hG : h ∈ G) (T U : IdealTriangulation S F E) :
    (Quotient.mk (pairSetoid G F E) (T, U) : Morphism G F E) =
      Quotient.mk _ (T.congr h, U.congr h) :=
  Quotient.sound ⟨h, hG, isImage_congr h T, isImage_congr h U⟩

/-- The identities: the class of `(T, U)` is the class of a pair of equal triangulations exactly
when `T` and `U` are isotopic. -/
theorem exists_mk_self_iff (T U : IdealTriangulation S F E) :
    (∃ V : IdealTriangulation S F E,
      (Quotient.mk (pairSetoid G F E) (T, U) : Morphism G F E) = Quotient.mk _ (V, V)) ↔
      T.IsIsotopic U (Equiv.refl E) := by
  constructor
  · rintro ⟨V, hV⟩
    obtain ⟨h, -, h1, h2⟩ := Quotient.exact hV
    have h3 := h1.trans h2.symm
    rwa [inv_mul_cancel, isImage_one_iff] at h3
  · intro h
    exact ⟨U, Quotient.sound ⟨1, G.one_mem, h, IsImage.refl U⟩⟩

/-- Inverses: the class of the exchanged pair depends only on the class of the pair. -/
theorem mk_swap {T U T' U' : IdealTriangulation S F E}
    (h : (Quotient.mk (pairSetoid G F E) (T, U) : Morphism G F E) = Quotient.mk _ (T', U')) :
    (Quotient.mk (pairSetoid G F E) (U, T) : Morphism G F E) = Quotient.mk _ (U', T') := by
  obtain ⟨h, hG, h1, h2⟩ := Quotient.exact h
  exact Quotient.sound ⟨h, hG, h2, h1⟩

/-- Automorphisms: a morphism from the type of `T` to itself, the class of a pair of images of `T`
under members of the group, is the class of `(T, T.congr k)` for a member `k` of the group. -/
theorem exists_mk_congr {T U V : IdealTriangulation S F E} {h h' : S ≃ₜ S} (hG : h ∈ G)
    (hG' : h' ∈ G) (hU : IsImage h T U) (hV : IsImage h' T V) :
    ∃ k ∈ G, (Quotient.mk (pairSetoid G F E) (U, V) : Morphism G F E) =
      Quotient.mk _ (T, T.congr k) := by
  refine ⟨h⁻¹ * h', G.mul_mem (G.inv_mem hG) hG', Quotient.sound ⟨h⁻¹, G.inv_mem hG, hU.symm, ?_⟩⟩
  have h1 : IsImage 1 (V.congr h⁻¹) (T.congr (h⁻¹ * h')) :=
    isIsotopic_of_isImage (hV.trans (isImage_congr h⁻¹ V)) (isImage_congr (h⁻¹ * h') T)
  have h2 := (isImage_congr h⁻¹ V).trans h1
  rwa [one_mul] at h2

end Pairs

/-! ### The groupoid -/

section Groupoid

variable {G : Subgroup (S ≃ₜ S)}

variable (G) in
/-- The object `|T|` of the groupoid. -/
def typeOf (T : IdealTriangulation S F E) : groupoid G F E :=
  (Quotient.mk _ T : CombinatorialType G F E)

/-- Objects: `|T|` and `|T'|` are equal exactly when the mapping class of a member of the group
carries `T` to `T'`. -/
theorem typeOf_eq_iff (T T' : IdealTriangulation S F E) :
    typeOf G T = typeOf G T' ↔ ∃ h ∈ G, IsImage h T T' :=
  Quotient.eq''

/-- The morphism `|T, U|` of the groupoid. -/
def pairHom (T U : IdealTriangulation S F E) (hTU : ∀ h ∈ G, IsImage h T T ↔ IsImage h U U) :
    typeOf G T ⟶ typeOf G U :=
  (⟨Quotient.mk _ (T, U), T, U, rfl, rfl, hTU, rfl⟩ : Hom _ _)

/-- Identities: `|T, T|` is the identity of `|T|`. -/
theorem pairHom_self (T : IdealTriangulation S F E) :
    pairHom T T (fun h (_ : h ∈ G) => Iff.rfl) = 𝟙 (typeOf G T) :=
  rfl

/-- Composition: `|T, U|` and `|U, V|` have the composite `|T, V|`. -/
theorem pairHom_comp {T U V : IdealTriangulation S F E}
    (hTU : ∀ h ∈ G, IsImage h T T ↔ IsImage h U U) (hUV : ∀ h ∈ G, IsImage h U U ↔ IsImage h V V) :
    pairHom T U hTU ≫ pairHom U V hUV =
      pairHom T V fun h hG => (hTU h hG).trans (hUV h hG) :=
  Subtype.ext (Hom.coe_comp rfl rfl)

/-- Inverses: `|T, U|` has the inverse `|U, T|`. -/
theorem inv_pairHom {T U : IdealTriangulation S F E}
    (hTU : ∀ h ∈ G, IsImage h T T ↔ IsImage h U U) :
    Groupoid.inv (pairHom T U hTU) = pairHom U T fun h hG => (hTU h hG).symm :=
  rfl

/-- Source and target: a morphism from `a` to `b` is a class of pairs of triangulations of these
types. -/
theorem mk_eq_and_mk_eq {a b : CombinatorialType G F E} (f : Hom a b)
    {T U : IdealTriangulation S F E} (hf : f.1 = Quotient.mk _ (T, U)) :
    Quotient.mk _ T = a ∧ Quotient.mk _ U = b := by
  obtain ⟨T', U', rfl, rfl, -, hf'⟩ := f.2
  obtain ⟨h, hG, h1, h2⟩ := Quotient.exact (hf.symm.trans hf')
  exact ⟨Quotient.sound ⟨h, hG, h1⟩, Quotient.sound ⟨h, hG, h2⟩⟩

/-- When the mapping classes that fix a triangulation fix all of them, as they do when the action is
free, then the morphisms of the groupoid are all the classes of pairs of triangulations, and the
class determines source and target. -/
theorem bijective_val
    (hfree : ∀ h ∈ G, ∀ T U : IdealTriangulation S F E, IsImage h T T → IsImage h U U) :
    Function.Bijective
      fun f : (a : CombinatorialType G F E) × (b : CombinatorialType G F E) × Hom a b =>
        f.2.2.1 := by
  constructor
  · rintro ⟨a, b, f⟩ ⟨a', b', f'⟩ (h : f.1 = f'.1)
    obtain ⟨T, U, rfl, rfl, -, hf⟩ := f.2
    obtain ⟨rfl, rfl⟩ := mk_eq_and_mk_eq f' (h.symm.trans hf)
    rw [Subtype.ext h]
  · intro m
    induction m using Quotient.inductionOn with | _ P
    exact ⟨⟨_, _, _, P.1, P.2, rfl, rfl, fun h hG => ⟨hfree h hG _ _, hfree h hG _ _⟩, rfl⟩, rfl⟩

/-- The automorphisms of an object form the mapping class group when the action is free: every
automorphism of `|T|` is given by a member `h` of the group, which is determined up to isotopy. -/
theorem exists_hom_end (T : IdealTriangulation S F E)
    (hfree : ∀ h ∈ G, IsImage h T T → (1 : S ≃ₜ S).IsotopicB h) :
    ∃ φ : G →* End (typeOf G T), Function.Surjective φ ∧
      ∀ h : G, φ h = 1 ↔ (1 : S ≃ₜ S).IsotopicB h := by
  have hfix : ∀ h ∈ G, IsImage h T T → ∀ U : IdealTriangulation S F E, IsImage h U U :=
    fun h hG h1 U => isImage_of_isotopicB (hfree h hG h1) (IsImage.refl U)
  have hinv (h : S ≃ₜ S) : IsImage h (T.congr h⁻¹) T := inv_inv h ▸ (isImage_congr h⁻¹ T).symm
  have hst (h k : S ≃ₜ S) (hG : h ∈ G) (kG : k ∈ G) :
      IsImage k T T ↔ IsImage k (T.congr h⁻¹) (T.congr h⁻¹) := by
    refine ⟨fun h1 => hfix k kG h1 _, fun h1 => ?_⟩
    have h2 := ((isImage_congr h⁻¹ T).fixes_iff k).1 h1
    rw [inv_inv] at h2
    have h3 := ((isImage_congr h T).fixes_iff _).1
      (hfix _ (G.mul_mem (G.mul_mem hG kG) (G.inv_mem hG)) h2 _)
    rwa [mul_assoc h, inv_mul_cancel_left, inv_mul_cancel_right] at h3
  let φ (h : G) : End (typeOf G T) :=
    (⟨Quotient.mk _ (T, T.congr (h : S ≃ₜ S)⁻¹), T, _, rfl, Quotient.sound ⟨h, h.2, hinv h⟩,
      fun k kG => hst h k h.2 kG, rfl⟩ : Hom _ _)
  have hmul (h k : G) : φ (h * k) = φ h * φ k := by
    refine (Subtype.ext (Hom.coe_comp (f := φ k) (g := φ h) (U := T.congr (k : S ≃ₜ S)⁻¹) rfl
      (Quotient.sound ?_))).symm
    refine ⟨(k : S ≃ₜ S)⁻¹, G.inv_mem k.2, isImage_congr _ T, (k : S ≃ₜ S)⁻¹,
      Homeomorph.IsotopicB.refl _, fun e => ?_⟩
    rw [congr_edgeSet, congr_edgeSet, Set.image_image]
    rfl
  refine ⟨MonoidHom.mk' φ hmul, fun f => ?_, fun h => ?_⟩
  · obtain ⟨U, hT, -, hU⟩ := Hom.exists_eq_mk f rfl
    obtain ⟨h, hG, h1⟩ := Quotient.exact hT
    refine ⟨⟨h, hG⟩, Subtype.ext (Eq.trans (Quotient.sound ?_) hU.symm)⟩
    exact ⟨1, G.one_mem, IsImage.refl T,
      mul_inv_cancel h⁻¹ ▸ (isImage_congr h⁻¹ T).symm.trans h1.symm⟩
  · refine Subtype.ext_iff.trans ⟨fun h1 => ?_, fun h1 => Quotient.sound ?_⟩
    · obtain ⟨k, kG, h2, h3⟩ := Quotient.exact h1
      have h4 := (hinv h).symm.trans (isImage_of_isotopicB (hfree k kG h2).symm h3)
      refine hfree h h.2 ?_
      simpa using h4.symm
    · exact ⟨1, G.one_mem, IsImage.refl T, isImage_of_isotopicB h1.symm (hinv h)⟩

variable (G) in
/-- There is an object exactly if the surface has an ideal triangulation with faces indexed by `F`
and edges indexed by `E`. -/
theorem nonempty_groupoid_iff : Nonempty (groupoid G F E) ↔ Nonempty (IdealTriangulation S F E) :=
  ⟨fun ⟨a⟩ => ⟨Quotient.out (show CombinatorialType G F E from a)⟩, fun ⟨T⟩ => ⟨typeOf G T⟩⟩

end Groupoid

/-! ### Examples -/

/-- Non-example: no homeomorphism carries the square cut by one diagonal to the square cut by the
other one with the same sides. -/
theorem not_isImage_square_squareFlip (h : (squareCornersᶜ : Set (unitInterval × unitInterval)) ≃ₜ
    (squareCornersᶜ : Set (unitInterval × unitInterval))) : ¬ IsImage h square squareFlip :=
  fun ⟨g, _, he⟩ => IdealTriangulationMovesSanity.not_isIsotopic_square_squareFlip.1 ⟨g, he⟩

/-- Example: the pair of the two cut squares, a flip, is a morphism that is no identity. -/
theorem mk_square_squareFlip_ne
    (G : Subgroup ((squareCornersᶜ : Set (unitInterval × unitInterval)) ≃ₜ
      (squareCornersᶜ : Set (unitInterval × unitInterval))))
    (V : IdealTriangulation (squareCornersᶜ : Set (unitInterval × unitInterval)) (Fin 2) (Fin 5)) :
    (Quotient.mk (pairSetoid G (Fin 2) (Fin 5)) (square, squareFlip) : Morphism G _ _) ≠
      Quotient.mk _ (V, V) :=
  fun h => IdealTriangulationMovesSanity.not_isIsotopic_square_squareFlip.2
    ((exists_mk_self_iff square squareFlip).1 ⟨V, h⟩)

/-- Example: the two cut squares have different types, for every group, and for the trivial group
the flip is a morphism from the one to the other. -/
theorem nonempty_flip :
    (∀ G, typeOf G square ≠ typeOf G squareFlip) ∧
      Nonempty (typeOf ⊥ square ⟶ typeOf ⊥ squareFlip) := by
  refine ⟨fun G h => ?_, ⟨pairHom square squareFlip fun h hG => ?_⟩⟩
  · obtain ⟨h, -, h1⟩ := (typeOf_eq_iff _ _).1 h
    exact not_isImage_square_squareFlip h h1
  · rw [Subgroup.mem_bot.1 hG]
    exact iff_of_true (IsImage.refl _) (IsImage.refl _)

/-- The relation depends on the group: in the disjoint union of two triangles the exchange of the
labels of the two triangles gives another triangulation, which is of the same type for the group of
all homeomorphisms and of another type for the trivial group. -/
theorem exists_mk_ne_mk_and_mk_eq_mk :
    ∃ T T' : IdealTriangulation (IdealRealization twoSide) (Fin 2) (Fin 2 × Fin 3),
      (Quotient.mk (pairSetoid ⊤ _ _) (T, T) : Morphism ⊤ _ _) = Quotient.mk _ (T', T') ∧
      (Quotient.mk (pairSetoid ⊥ _ _) (T, T) : Morphism ⊥ _ _) ≠ Quotient.mk _ (T', T') := by
  obtain ⟨⟨T', hT'⟩, hall⟩ := IdealTriangulationMovesSanity.not_isIsotopic_twoTriangles_swap
  obtain ⟨⟨g, hg⟩, hnot⟩ := hall T' hT'
  refine ⟨twoTriangles, T', Quotient.sound ⟨g, Subgroup.mem_top g, ?_, ?_⟩, fun h => hnot ?_⟩
  · exact ⟨g, Homeomorph.IsotopicB.refl g, hg⟩
  · exact ⟨g, Homeomorph.IsotopicB.refl g, hg⟩
  · obtain ⟨k, hk, h1, -⟩ := Quotient.exact h
    rw [Subgroup.mem_bot] at hk
    rwa [hk] at h1

/-- Example: in the disjoint union of two triangles the exchange of the triangles gives an
automorphism that is no identity. -/
theorem exists_nontrivial_hom :
    ∃ a : groupoid (⊤ : Subgroup (IdealRealization pairSide ≃ₜ IdealRealization pairSide)) (Fin 2)
      (Fin 2 × Fin 3), Nontrivial (a ⟶ a) := by
  let T := trianglePair
  have he (e : Fin 2 × Fin 3) : (T.congr exchange).edgeSet e = T.edgeSet (exchangeLabel e) := by
    rw [congr_edgeSet, exchange_image_edgeSet]
  have hst (k : IdealRealization pairSide ≃ₜ IdealRealization pairSide) :
      IsImage k T T ↔ IsImage k (T.congr exchange) (T.congr exchange) := by
    refine exists_congr fun g => and_congr_right fun _ => ?_
    simp only [he]
    exact exchangeLabel.forall_congr_right (q := fun e => g '' T.edgeSet e = T.edgeSet e) |>.symm
  refine ⟨typeOf ⊤ T, ⟨𝟙 _, (⟨Quotient.mk _ (T, T.congr exchange), T, _, rfl, Quotient.sound
    ⟨exchange⁻¹, Subgroup.mem_top _, (isImage_congr exchange T).symm⟩, fun k _ => hst k, rfl⟩ :
      Hom _ _), fun h => ?_⟩⟩
  obtain ⟨k, -, h1, h2⟩ := Quotient.exact (congrArg Subtype.val h)
  refine not_isIsotopic_congr_exchange ?_
  have h3 := h1.symm.trans h2
  rwa [mul_inv_cancel] at h3

/-- Example: the half-twist of the sphere with three punctures carries a triangulation with three
edges to the same triangulation with the edges `1` and `2` exchanged. -/
theorem exists_isImage_relabel_swap :
    ∃ (n : ℕ) (T : IdealTriangulation (FareySet.ModelSurface FareySet.Modular.sanov
        FareySet.Modular.Cusp (Fin 3)) (Fin n) (Fin 3)) (h : FareySet.ModelSurface
        FareySet.Modular.sanov FareySet.Modular.Cusp (Fin 3) ≃ₜ FareySet.ModelSurface
        FareySet.Modular.sanov FareySet.Modular.Cusp (Fin 3)),
      IsImage h T (T.relabel (Equiv.swap 1 2)) := by
  obtain ⟨n, T, -, -, -, h, -, -, -, he⟩ :=
    FareySet.IdealTriangulation.exists_homeomorph_image_edgeSet_of_smul_eq_reindex
      (FareySet.Modular.shift_smul_thricePuncturedSphere
        (FareySet.Modular.toPerm_mem_orderNormalizer_sanov FareySet.Modular.shift))
  refine ⟨n, T, h, h, Homeomorph.IsotopicB.refl h, fun e => ?_⟩
  rw [he, ← relabel_edgeSet T (Equiv.swap 1 2), Equiv.swap_apply_self]

/-! ### The lifted form -/

section Lift

open FareySet FareySet.IdealTriangulation Filter Topology

variable [T2Space S] [LocallyCompactSpace S] [LocallyConnectedSpace S] {Γ C X ι : Type*} [Group Γ]
  [CircularOrder C] [MulAction Γ C] [TopologicalSpace X] [MulAction Γ X] [SimplyConnectedSpace X]
  {p : X → S} {cusp : C → Filter X}

omit [T2Space S] [LocallyCompactSpace S] [LocallyConnectedSpace S] in
/-- A homeomorphism of the universal cover over a homeomorphism of the surface that runs into the
cusp `d` near the cusp `c` carries the neighbourhoods of `c` to those of `d`. -/
theorem map_cusp_le (T : FareySet.IdealTriangulation Γ p cusp ι) {Φ : S ≃ₜ S} {Φ' : X ≃ₜ X}
    (hp : ∀ x, p (Φ' x) = Φ (p x)) {c d : C} (hc : (Filter.map Φ' (cusp c) ⊓ cusp d).NeBot) :
    Filter.map Φ' (cusp c) ≤ cusp d := by
  have := T.cusp_neBot c
  obtain ⟨c', hc'⟩ := T.exists_le_cusp (Filter.map Φ' (cusp c)) inferInstance
    (by
      rw [tendsto_map'_iff]
      have h1 : p ∘ Φ' = Φ ∘ p := funext hp
      rw [h1]
      exact Φ.isClosedEmbedding.tendsto_cocompact.comp (T.tendsto_cusp c))
    (fun A hA => by
      obtain ⟨B, hB, hBA, hBc⟩ := T.exists_isPreconnected_cusp c _ hA
      exact ⟨Φ' '' B, image_mem_map hB, Set.image_subset_iff.2 hBA,
        hBc.image _ Φ'.continuous.continuousOn⟩)
  have h1 : (cusp c' ⊓ cusp d).NeBot := hc.mono (inf_le_inf_right _ hc')
  have h2 : c' = d := by
    by_contra hne
    exact h1.ne (T.disjoint_cusp c' d hne).eq_bot
  rwa [h2] at hc'

/-- Link with the lifted form: let `T` and `T'` be the lifts of the triangulations `T₀` and `T₀'` to
the universal cover, and let a homeomorphism `Φ` of the surface have a lift that acts on the cusps
by the symmetry `φ` of the Farey set.  If `T₀'` is the image of `T₀` under the mapping class of `Φ`,
then `T'` is the image of `T` under `φ`. -/
theorem map_eq_of_isImage (T T' : FareySet.IdealTriangulation Γ p cusp ι) (φ : orderNormalizer Γ C)
    {n n' : ℕ} {T₀ : Surface.IdealTriangulation S (Fin n) ι}
    {T₀' : Surface.IdealTriangulation S (Fin n') ι} {π : C × C × C → Fin n × Fin 3}
    {π' : C × C × C → Fin n' × Fin 3} (hπ : IsCornerMap Γ T.label T₀.side π)
    (hL : HasFaceLifts p cusp T.label T₀ π) (hπ' : IsCornerMap Γ T'.label T₀'.side π')
    (hL' : HasFaceLifts p cusp T'.label T₀' π') {Φ : S ≃ₜ S} {Φ' : X ≃ₜ X}
    (hp : ∀ x, p (Φ' x) = Φ (p x))
    (hφ : ∀ c : C, (Filter.map Φ' (cusp c) ⊓ cusp ((φ : Equiv.Perm C) c)).NeBot)
    (h : IsImage Φ T₀ T₀') : T' = T.map φ := by
  have hcor : ∀ v x y : C, IsCorner (T.map φ).label v x y ↔
      IsCorner T.label ((φ : Equiv.Perm C).symm v) ((φ : Equiv.Perm C).symm x)
        ((φ : Equiv.Perm C).symm y) := by
    intro v x y
    exact and_congr (orderNormalizer.sbtw_apply_iff φ⁻¹).symm Iff.rfl
  have hto : ∀ {g g' : Γ}, (∀ x : C, (φ : Equiv.Perm C) (g • x) = g' • (φ : Equiv.Perm C) x) →
      ∀ v v' : C, g • (φ : Equiv.Perm C).symm v = (φ : Equiv.Perm C).symm v' ↔ g' • v = v' := by
    intro g g' hg v v'
    rw [Equiv.eq_symm_apply, hg, Equiv.apply_symm_apply]
  have h1 : IsCornerMap Γ (T.map φ).label (T₀.congr Φ).side
      (fun c => π ((φ : Equiv.Perm C).symm c.1, (φ : Equiv.Perm C).symm c.2.1,
        (φ : Equiv.Perm C).symm c.2.2)) := by
    refine ⟨fun v x y hc => hπ.label_eq _ _ _ ((hcor v x y).1 hc),
      fun v x y hc => hπ.rotate _ _ _ ((hcor v x y).1 hc), fun c => ?_,
      fun v x y v' x' y' hc hc' => ?_⟩
    · obtain ⟨v, x, y, hv, hc⟩ := hπ.surj c
      refine ⟨(φ : Equiv.Perm C) v, (φ : Equiv.Perm C) x, (φ : Equiv.Perm C) y, ?_, ?_⟩
      · rw [hcor]
        simpa using hv
      · simpa using hc
    · rw [hπ.eq_iff _ _ _ _ _ _ ((hcor v x y).1 hc) ((hcor v' x' y').1 hc')]
      simp only [Prod.smul_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨g, h1, h2, h3⟩
        obtain ⟨g', hg'⟩ := φ.2.2.1 g
        exact ⟨g', (hto hg' v v').1 h1, (hto hg' x x').1 h2, (hto hg' y y').1 h3⟩
      · rintro ⟨g', h1, h2, h3⟩
        obtain ⟨g, hg⟩ := φ.2.2.2 g'
        exact ⟨g, (hto hg v v').2 h1, (hto hg x x').2 h2, (hto hg y y').2 h3⟩
  have h2 : HasFaceLifts p cusp (T.map φ).label (T₀.congr Φ)
      (fun c => π ((φ : Equiv.Perm C).symm c.1, (φ : Equiv.Perm C).symm c.2.1,
        (φ : Equiv.Perm C).symm c.2.2)) := by
    intro v x y hc
    obtain ⟨L, l1, l2, l3, l4, l5⟩ := hL _ _ _ ((hcor v x y).1 hc)
    have key : ∀ c : C, Filter.map Φ' (cusp ((φ : Equiv.Perm C).symm c)) ≤ cusp c := fun c => by
      have h3 := map_cusp_le T hp (hφ ((φ : Equiv.Perm C).symm c))
      rwa [Equiv.apply_symm_apply] at h3
    exact ⟨Φ' ∘ L, Φ'.continuous.comp l1, fun z => by
        rw [Function.comp_apply, hp, l2]
        rfl,
      tendsto_map.comp l3 |>.mono_right (key v), tendsto_map.comp l4 |>.mono_right (key x),
      tendsto_map.comp l5 |>.mono_right (key y)⟩
  exact ext_label <| label_eq_of_isIsotopic T.isQuotientCoveringMap T.disjoint_cusp T.map_smul_cusp
    T.tendsto_cusp (fun l hl hc ht => T.exists_le_cusp l hl ht hc)
    ⟨(T.map φ).label_smul, (T.map φ).exists_smul_eq, (T.map φ).label_eq_none_of_isDiag,
      (T.map φ).not_crosses, (T.map φ).finite_crosses, (T.map φ).exists_crosses,
      (T.map φ).exists_three⟩
    ⟨T'.label_smul, T'.exists_smul_eq, T'.label_eq_none_of_isDiag, T'.not_crosses,
      T'.finite_crosses, T'.exists_crosses, T'.exists_three⟩
    h1 hπ' h2 hL' ((isImage_iff_isIsotopic_congr Φ T₀ T₀').1 h)

/-- Link with the morphisms on the Farey set: let `T`, `U`, `T'`, `U'` be the lifts of `T₀`, `U₀`,
`T₀'`, `U₀'` to the universal cover, and let the lifts of the homeomorphisms of `G` act on the cusps
by symmetries of the Farey set.  If the pairs `(T₀, U₀)` and `(T₀', U₀')` give the same morphism,
then the pairs `(T, U)` and `(T', U')` give the same morphism of `FareySet.modularGroupoid`. -/
theorem isModularHom_of_mk_eq_mk {G : Subgroup (S ≃ₜ S)}
    (hG : ∀ h ∈ G, ∃ (Φ' : X ≃ₜ X) (φ : orderNormalizer Γ C), (∀ x, p (Φ' x) = h (p x)) ∧
      ∀ c : C, (Filter.map Φ' (cusp c) ⊓ cusp ((φ : Equiv.Perm C) c)).NeBot)
    {n : ℕ} {T₀ U₀ T₀' U₀' : Surface.IdealTriangulation S (Fin n) ι}
    (h : (Quotient.mk (pairSetoid G (Fin n) ι) (T₀, U₀) : Morphism G (Fin n) ι) =
      Quotient.mk _ (T₀', U₀'))
    {T U T' U' : FareySet.IdealTriangulation Γ p cusp ι}
    (hT : ∃ π, IsCornerMap Γ T.label T₀.side π ∧ HasFaceLifts p cusp T.label T₀ π)
    (hU : ∃ π, IsCornerMap Γ U.label U₀.side π ∧ HasFaceLifts p cusp U.label U₀ π)
    (hT' : ∃ π, IsCornerMap Γ T'.label T₀'.side π ∧ HasFaceLifts p cusp T'.label T₀' π)
    (hU' : ∃ π, IsCornerMap Γ U'.label U₀'.side π ∧ HasFaceLifts p cusp U'.label U₀' π)
    {a b : modularGroupoid Γ p cusp ι} (f : a ⟶ b) (hf : T.IsModularHom U f) :
    T'.IsModularHom U' f := by
  obtain ⟨k, hk, h1, h2⟩ := Quotient.exact h
  obtain ⟨Φ', φ, hp, hφ⟩ := hG k hk
  obtain ⟨π₁, t1, t2⟩ := hT
  obtain ⟨π₂, u1, u2⟩ := hU
  obtain ⟨π₃, t1', t2'⟩ := hT'
  obtain ⟨π₄, u1', u2'⟩ := hU'
  rw [map_eq_of_isImage T T' φ t1 t2 t1' t2' hp hφ h1,
    map_eq_of_isImage U U' φ u1 u2 u1' u2' hp hφ h2]
  exact hf.smul φ

end Lift

end Published2.ModularGroupoid.MorphismSanity
