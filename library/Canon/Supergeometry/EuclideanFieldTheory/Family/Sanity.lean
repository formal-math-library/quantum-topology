/-
Tests for families of super Euclidean manifolds of dimension 0|1.
-/
import Canon.Lemmas.Checks.Supergeometry.OddFamilies
import Canon.Lemmas.Supergeometry.Line.Flat
import Canon.Lemmas.Supergeometry.OddFrames
import Canon.Supergeometry.EuclideanFieldTheory.Family

/-!
# Tests for families of odd lines

A family over a supermanifold of dimension `p|q` is near each point a supermanifold of dimension
`p|q+1` with an odd coordinate, which is determined up to the isometries of `ℝ^{0|1}` that depend on
the parameters.  Products with `ℝ^{0|1}`, their open parts and their quotients by isometries are
families, among them a family over the circle that is no product.  The isometries of products are
the isometries `θ ↦ η + ε θ` that depend on the parameters.
-/

namespace Supermanifold.OddFamilyTests

open TopologicalSpace Set SuperCommAlgebra OddFamily

universe u

section Charts

variable {S : Supermanifold.{u}} (Y : OddFamily S)

/-- The total space is locally homeomorphic to the space of parameters. -/
theorem isLocalHomeomorph_proj : IsLocalHomeomorph Y.proj.toContinuousMap :=
  isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun y =>
    let ⟨c, hc, hy⟩ := Y.exists_chart y
    ⟨c.domain, c.domain.2.mem_nhds hy, (Y.isOpenEmbedding c hc).1⟩

/-- Each point has a neighbourhood that is isomorphic to a supermanifold with one odd dimension more
than the parameters. -/
theorem exists_iso (y : Y.total.space) : ∃ (U : Opens Y.total.space) (P : Supermanifold.{u})
    (f : Hom P (Y.total.sub U)) (g : Hom (Y.total.sub U) P), y ∈ U ∧ f.comp g = .id _ ∧
      g.comp f = .id _ ∧ P.evenDim = S.evenDim ∧ P.oddDim = S.oddDim + 1 := by
  obtain ⟨c, hc, hy⟩ := Y.exists_chart y
  obtain ⟨g, f, η, -, -, h, h'⟩ := Checks.exists_iso (Y.isOpenEmbedding c hc) le_rfl
    (V := ⟨_, Checks.isOpen_image (Y.isOpenEmbedding c hc) le_rfl⟩) rfl
  exact ⟨c.domain, _, g, toOddLine f η, hy, h, h', rfl, rfl⟩

variable {Y}

/-- On the domain of a chart with the coordinate `θ` every function is `a + θ b` for exactly one
pair of functions `a` and `b` of the parameters. -/
theorem existsUnique_eq_add_mul {c : OddChart Y.total} (hc : c ∈ Y.atlas) {V : Opens S.space}
    (hV : Y.proj.toContinuousMap '' c.domain = V)
    (h : c.domain ≤ Opens.comap Y.proj.toContinuousMap V) (x : Y.total.functions c.domain) :
    ∃! ab : S.functions V × S.functions V, Y.total.restrict h (Y.proj.pullback V ab.1) +
      c.coord * Y.total.restrict h (Y.proj.pullback V ab.2) = x := by
  have k := (Checks.bijective_add_mul (Y.isOpenEmbedding c hc) le_rfl hV h).existsUnique x
  rwa [Y.total.restrict_refl] at k

/-- The coordinate of a chart is nowhere zero. -/
theorem coord_ne_zero {c : OddChart Y.total} (hc : c ∈ Y.atlas) {U : Opens Y.total.space}
    (hU : U ≤ c.domain) (h : ∃ y, y ∈ U) : Y.total.restrict hU c.coord ≠ 0 :=
  let ⟨_, hy⟩ := h
  Checks.restrict_coord_ne_zero (Y.isOpenEmbedding c hc) hU hy

/-- If the coordinates `θ` and `s θ` are both charts then `s` is one or minus one. -/
theorem eq_one_or_eq_neg_one_of_mem_atlas {c c' : OddChart Y.total} (hc : c ∈ Y.atlas)
    (hc' : c' ∈ Y.atlas) {U : Opens Y.total.space} (h : U ≤ c.domain) (h' : U ≤ c'.domain)
    (hU : ∃ y, y ∈ U) {s : ℝ} (e : Y.total.restrict h' c'.coord = s • Y.total.restrict h c.coord) :
    s = 1 ∨ s = -1 :=
  let ⟨_, hy⟩ := hU
  Checks.eq_one_or_neg_one (Y.isOpenEmbedding c hc) h h'
    (fun y hy => Y.isometricAt c hc c' hc' y (h hy) (h' hy)) hy e

/-- On the whole of their overlap two charts differ by exactly one isometry of the odd line that
depends on the parameters. -/
theorem existsUnique_transition {c c' : OddChart Y.total} (hc : c ∈ Y.atlas) (hc' : c' ∈ Y.atlas)
    {V : Opens S.space} (hV : Y.proj.toContinuousMap '' (c.domain ⊓ c'.domain : Opens _) = V)
    (h : c.domain ⊓ c'.domain ≤ Opens.comap Y.proj.toContinuousMap V) :
    ∃! g : OddIsometry (S.functions V), Y.total.restrict inf_le_right c'.coord =
      Y.total.restrict h (Y.proj.pullback V g.translation) +
        Y.total.restrict h (Y.proj.pullback V g.sign) * Y.total.restrict inf_le_left c.coord :=
  Checks.existsUnique_isometry (Y.isOpenEmbedding c hc) inf_le_left inf_le_right
    (fun y hy => Y.isometricAt c hc c' hc' y hy.1 hy.2) hV h

/-- Every family has a largest atlas. -/
theorem exists_maximal (Y : OddFamily S) : ∃ Y' : OddFamily S,
    (∃ (φ : Isometry (.id S) Y' Y) (ψ : Isometry (.id S) Y Y'),
      φ.map.comp ψ.map = .id _ ∧ ψ.map.comp φ.map = .id _) ∧
    ∀ c : OddChart Y'.total, c.IsOpenEmbedding Y'.proj → (∀ c' ∈ Y'.atlas, ∀ y ∈ c.domain,
      y ∈ c'.domain → c.IsometricAt Y'.proj c' y) → c ∈ Y'.atlas :=
  ⟨Checks.maximal Y, ⟨⟨.id _, rfl, fun _ hc => hc.2⟩, ⟨.id _, rfl, fun d hd _ hc y hy hy' =>
    (hc.2 d hd y hy' hy).symm⟩, rfl, rfl⟩, fun _ hc h => ⟨hc, fun d hd =>
      h d ⟨Y.isOpenEmbedding d hd, Y.isometricAt d hd⟩⟩⟩

end Charts

section Isometries

variable {S S' : Supermanifold.{u}} {f : Hom S' S}

/-- The isometries of products over a morphism of the parameters are the isometries of the odd line
that depend on the parameters. -/
theorem bijective_lineIsometry : Function.Bijective (lineIsometry f) :=
  ⟨fun _ _ h => (oddLineMap_injective (congrArg Isometry.map h)).2, fun e =>
    let ⟨g, hg⟩ := exists_eq_lineIsometry e
    ⟨g, hg.symm⟩⟩

/-- These isometries are `θ ↦ η + ε θ`. -/
theorem onGlobal_lineIsometry (g : OddIsometry (S'.functions ⊤)) :
    (lineIsometry f g).map.onGlobal (oddTheta ⊤) = (oddLineProj S').onGlobal g.translation +
      (oddLineProj S').onGlobal g.sign * oddTheta ⊤ := by
  rw [Checks.oddLineProj_onGlobal, Checks.oddLineProj_onGlobal]
  exact (oddLineMap_onGlobal f g).trans g.inclOdd_add_inclOdd_mul_theta.symm

/-- For an odd function `η` of the parameters there is the isometry `θ ↦ η + θ`.  It fixes all
points. -/
theorem exists_odd_translation {η : S.functions ⊤} (hη : (S.functions ⊤).parity η = -η) :
    ∃ e : Isometry (.id S) (line S) (line S),
      e.map.onGlobal (oddTheta ⊤) = (oddLineProj S).onGlobal η + oddTheta ⊤ ∧
        ∀ y, e.map.toContinuousMap y = y := by
  let g : OddIsometry (S.functions ⊤) := .ofParts 1 η (map_one _) (one_mul _) hη
  refine ⟨lineIsometry (.id S) g, (onGlobal_lineIsometry g).trans (congrArg (_ + ·) ?_),
    fun _ => rfl⟩
  rw [show g.sign = 1 from rfl, map_one]
  exact one_mul _

/-- There is the isometry `θ ↦ -θ`. -/
theorem exists_reflection (S : Supermanifold.{u}) :
    ∃ e : Isometry (.id S) (line S) (line S), e.map.onGlobal (oddTheta ⊤) = -oddTheta ⊤ := by
  let g : OddIsometry (S.functions ⊤) := .ofParts (-1) 0 (by rw [map_neg, map_one])
    (by rw [neg_mul_neg, one_mul]) (by rw [map_zero, neg_zero])
  exact ⟨lineIsometry (.id S) g,
    (oddLineMap_onGlobal _ g).trans (ThetaPair.ext neg_zero.symm rfl)⟩

/-- An isometry of products over a morphism of the parameters is determined by the image of the odd
coordinate. -/
theorem isometry_ext {e e' : Isometry f (line S') (line S)}
    (h : e.map.onGlobal (oddTheta ⊤) = e'.map.onGlobal (oddTheta ⊤)) : e = e' :=
  Isometry.ext (oddLine_hom_ext (e.proj_comp.trans e'.proj_comp.symm) h)

/-- A morphism that is `θ ↦ s θ` in charts is an isometry only if `s` is one or minus one. -/
theorem eq_one_or_eq_neg_one_of_isometry {Y' : OddFamily S'} {Y : OddFamily S}
    (e : Isometry f Y' Y) {c' : OddChart Y'.total} (hc' : c' ∈ Y'.atlas) {c : OddChart Y.total}
    (hc : c ∈ Y.atlas) {U : Opens Y'.total.space} (h : U ≤ c'.domain)
    (h' : U ≤ (c.pullback e.map).domain) (hU : ∃ y, y ∈ U) {s : ℝ}
    (hs : Y'.total.restrict h' (c.pullback e.map).coord = s • Y'.total.restrict h c'.coord) :
    s = 1 ∨ s = -1 :=
  let ⟨_, hy⟩ := hU
  Checks.eq_one_or_neg_one (Y'.isOpenEmbedding c' hc') h h'
    (fun y hy => e.isometricAt c' hc' c hc y (h hy) (h' hy)) hy hs

end Isometries

section Examples

/-- Morphisms to the product of a supermanifold with `ℝ^{0|1}` are given by a morphism to the
supermanifold and an odd function. -/
theorem existsUnique_hom_line (S T : Supermanifold.{u}) (f : Hom T S) {η : T.functions ⊤}
    (hη : (T.functions ⊤).parity η = -η) :
    ∃! g : Hom T (line S).total, (line S).proj.comp g = f ∧ g.onGlobal (oddTheta ⊤) = η :=
  ⟨toOddLine f ⟨η, hη⟩, ⟨oddLineProj_comp_toOddLine _ _, toOddLine_onGlobal _ _⟩, fun _ hg =>
    oddLine_hom_ext (hg.1.trans (oddLineProj_comp_toOddLine _ _).symm)
      (hg.2.trans (toOddLine_onGlobal f ⟨η, hη⟩).symm)⟩

/-- The open parts of a family are families. -/
theorem exists_range_eq {S : Supermanifold.{u}} (Y : OddFamily S) (U : Opens Y.total.space) :
    ∃ (Y' : OddFamily S) (e : Isometry (.id S) Y' Y),
      Topology.IsOpenEmbedding e.map.toContinuousMap ∧ range e.map.toContinuousMap = U :=
  ⟨Checks.part Y U, Checks.partIncl Y U, U.2.isOpenEmbedding_subtypeVal, Subtype.range_coe⟩

/-- The disjoint union of finitely many products is a family. -/
theorem exists_copies (S : Supermanifold.{u}) (k : ℕ) : ∃ (Y : OddFamily S)
    (e : Fin k → Isometry (.id S) (line S) Y),
      Function.Bijective fun x : Fin k × S.space => (e x.1).map.toContinuousMap x.2 :=
  ⟨.disjointUnion (fun _ : Fin k => line S) (fun _ => rfl) fun _ => rfl,
    fun i => OddFamily.disjointUnionIncl (Y := fun _ : Fin k => line S) i,
    ⟨fun _ _ h => Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.ext_iff.1 h).2), fun y =>
      ⟨(y.1, y.2), rfl⟩⟩⟩

/-- The product of `ℝ^{0|1}` with a covering of the parameters is a family over the parameters. -/
theorem exists_covering {S E : Supermanifold.{u}} (q : Hom E S)
    (hq : ∀ x, ∃ U : Opens E.space, x ∈ U ∧ q.IsOpenEmbeddingOn U) :
    ∃ (Y : OddFamily S) (e : Isometry q (line E) Y), Function.Bijective e.map.toContinuousMap := by
  refine ⟨Checks.coveringLine q hq, ⟨.id (oddLine E), rfl, ?_⟩, Function.bijective_id⟩
  rintro _ rfl _ ⟨U, -, rfl⟩ x - hx
  exact Checks.isometricAt_thetaChart _ trivial hx

/-- Over the circle `ℝ/ℤ` there is a family with one point over each parameter whose monodromy
changes the sign of the odd coordinate.  Its pullback to the line is a product, but there is no
isometry from it to a product. -/
theorem exists_monodromy : ∃ (Y : OddFamily integerTranslations.quotient)
    (e : Isometry integerTranslations.toQuotient (line realLine) Y),
    e.map.comp (oddLineMap (lineTranslation 1) (Checks.signIsometry _ (-1))) = e.map ∧
      Function.Bijective Y.proj.toContinuousMap ∧ IsEmpty (Isometry (.id _) Y (line _)) := by
  let χ := zpowersHom ℤˣ (-1)
  have hχ : χ (.ofAdd 1) = -1 := zpow_one _
  have : ConnectedSpace realLine.space :=
    isConnected_iff_connectedSpace.1 (isConnected_univ (α := EuclideanSpace ℝ (Fin 1)))
  refine ⟨Checks.flat integerTranslations χ, Checks.toFlat integerTranslations χ, ?_,
    Checks.bijective_flatProj _ _, Checks.isEmpty_isometry_flat integerTranslations χ hχ⟩
  refine (congrArg (Hom.comp _) ?_).trans
    ((Checks.flatCovering integerTranslations χ).toQuotient_comp_act (.ofAdd 1))
  exact (congrArg₂ (fun r ε => oddLineMap (lineTranslation r) (Checks.signIsometry _ ε))
    Int.cast_one hχ).symm

end Examples

end Supermanifold.OddFamilyTests
