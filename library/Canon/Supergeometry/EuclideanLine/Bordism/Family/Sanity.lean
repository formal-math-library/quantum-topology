/-
Tests for families of super Euclidean manifolds of dimension 1|1.
-/
import Canon.Lemmas.Supergeometry.Line.IsometryGroup
import Canon.Lemmas.Supergeometry.Line.LocalModel
import Canon.Lemmas.Supergeometry.Line.Spin
import Canon.Supergeometry.EuclideanLine.Bordism.Family

/-!
# Tests for families of super Euclidean lines and circles

The charts of a family over a superdomain of dimension `p|q` are superdomains of dimension
`p+1|q+1`.  The charts determine the isometries between them, and every family has an atlas for
which one isometry serves on the whole of each overlap.  Products with `ℝ^{1|1}`, their open parts
and their quotients by isometries are families, among them the circles with both spin structures and
a family over the circle that is no product.  The isometries of products are the isometries of the
line that depend on the parameters.
-/

namespace Supermanifold.LineFamilyTests

open TopologicalSpace Set SuperCommAlgebra LineFamily

universe u

section Charts

variable {S : Supermanifold.{u}}

/-- The projection of a family to the parameters is open. -/
theorem isOpenMap_proj (Y : LineFamily S) : IsOpenMap Y.proj.toContinuousMap := fun O hO => by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨c, hc, hyc⟩ := Y.exists_chart y
  exact ⟨_, image_mono inter_subset_left, (Y.isOpenEmbedding c hc).isOpen_image
    (hO.inter c.domain.2) inter_subset_right, y, ⟨hy, hyc⟩, rfl⟩

/-- Over a superdomain of dimension `p|q` the charts of a family are isomorphic to superdomains of
dimension `p+1|q+1`. -/
theorem exists_iso {p q : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))}
    (Y : LineFamily (superDomain p q W)) {c : LineChart Y.total} (hc : c ∈ Y.atlas) :
    ∃ (V : Opens (EuclideanSpace ℝ (Fin (p + 1))))
      (f : Hom (superDomain (p + 1) (q + 1) V) (Y.total.sub c.domain))
      (g : Hom (Y.total.sub c.domain) (superDomain (p + 1) (q + 1) V)),
        f.comp g = .id _ ∧ g.comp f = .id _ :=
  (Y.isOpenEmbedding c hc).exists_iso

/-- The odd coordinate of a chart is nowhere zero. -/
theorem odd_ne_zero {S : Supermanifold.{0}} (Y : LineFamily S) {c : LineChart Y.total}
    (hc : c ∈ Y.atlas) {U : Opens Y.total.space} (hU : U ≤ c.domain) (h : ∃ y, y ∈ U) :
    Y.total.restrict hU c.coords.odd ≠ 0 :=
  let ⟨_, hy⟩ := h
  (Y.isOpenEmbedding c hc).restrict_odd_ne_zero hU hy

/-- If the coordinates `(t, θ)` and `(r t, s θ)` are both charts then `r` is one, and `s` is one or
minus one. -/
theorem eq_one_of_mem_atlas {S : Supermanifold.{0}} (Y : LineFamily S) {c c' : LineChart Y.total}
    (hc : c ∈ Y.atlas) (hc' : c' ∈ Y.atlas) {U : Opens Y.total.space} (h : U ≤ c.domain)
    (h' : U ≤ c'.domain) (hU : ∃ y, y ∈ U) {r s : ℝ}
    (ht : Y.total.restrict h' c'.coords.time = r • Y.total.restrict h c.coords.time)
    (ho : Y.total.restrict h' c'.coords.odd = s • Y.total.restrict h c.coords.odd) :
    r = 1 ∧ (s = 1 ∨ s = -1) :=
  let ⟨y, hy⟩ := hU
  (Y.isometricAt c hc c' hc' y (h hy) (h' hy)).eq_one (Y.isOpenEmbedding c hc) hy ht ho

/-- Near the parameters of each point the charts determine the isometries of the line between them,
and these satisfy the cocycle condition. -/
theorem eq_mul_of_sendsAt {S : Supermanifold.{0}} (Y : LineFamily S) {c c' c'' : LineChart Y.total}
    (hc : c ∈ Y.atlas) {y : Y.total.space} {V V' V'' : Opens S.space}
    {g : LineIsometry (S.functions V)} {g' : LineIsometry (S.functions V')}
    {g'' : LineIsometry (S.functions V'')} (h : c.SendsAt Y.proj c' g y)
    (h' : c'.SendsAt Y.proj c'' g' y) (h'' : c.SendsAt Y.proj c'' g'' y) :
    ∃ (U : Opens S.space) (k : U ≤ V) (k' : U ≤ V') (k'' : U ≤ V''), Y.proj.toContinuousMap y ∈ U ∧
      g''.map (S.restrict k'') = g'.map (S.restrict k') * g.map (S.restrict k) := by
  obtain ⟨U, k, k', hU, e⟩ := h''.unique (Y.isOpenEmbedding c hc) (h.mul h')
  refine ⟨U, k'.trans inf_le_left, k'.trans inf_le_right, k, hU, e.trans ?_⟩
  rw [LineIsometry.map_mul, lineIsometry_restrict_restrict, lineIsometry_restrict_restrict]

/-- Every family has a largest atlas. -/
theorem exists_maximal (Y : LineFamily S) : ∃ Y' : LineFamily S,
    (∃ (φ : Isometry (.id S) Y' Y) (ψ : Isometry (.id S) Y Y'),
      φ.map.comp ψ.map = .id _ ∧ ψ.map.comp φ.map = .id _) ∧
    ∀ c : LineChart Y'.total, c.IsOpenEmbedding Y'.proj → (∀ c' ∈ Y'.atlas, ∀ y ∈ c.domain,
      y ∈ c'.domain → c.IsometricAt Y'.proj c' y) → c ∈ Y'.atlas :=
  let A : Set (LineChart Y.total) := {c | c.IsOpenEmbedding Y.proj ∧ ∀ d ∈ Y.atlas, ∀ y ∈ c.domain,
    y ∈ d.domain → c.IsometricAt Y.proj d y}
  have hY (c) (hc : c ∈ Y.atlas) : c ∈ A := ⟨Y.isOpenEmbedding c hc, Y.isometricAt c hc⟩
  ⟨Y.withAtlas (A := A) (fun _ h => h.1) (fun _ h => h.2) fun y =>
    let ⟨c, hc, hy⟩ := Y.exists_chart y
    ⟨c, hY c hc, hy⟩, Y.exists_isometry_withAtlas .., fun _ hc h => ⟨hc, fun d hd => h d (hY d hd)⟩⟩

/-- Every family has an atlas whose charts differ, on the whole of each overlap, by exactly one
isometry that depends on the parameters of the points of the overlap. -/
theorem exists_transition {S : Supermanifold.{0}} (Y : LineFamily S) : ∃ Y' : LineFamily S,
    (∃ (φ : Isometry (.id S) Y' Y) (ψ : Isometry (.id S) Y Y'),
      φ.map.comp ψ.map = .id _ ∧ ψ.map.comp φ.map = .id _) ∧
    ∀ c ∈ Y'.atlas, ∀ c' ∈ Y'.atlas, ∃ (U : Opens S.space)
      (hU : c.domain ⊓ c'.domain ≤ Opens.comap Y'.proj.toContinuousMap U),
      (∀ s ∈ U, ∃ y ∈ c.domain ⊓ c'.domain, Y'.proj.toContinuousMap y = s) ∧
        ∃! g : LineIsometry (S.functions U), c'.coords.map (Y'.total.restrict inf_le_right) =
          (g.map ((Y'.total.restrict hU).comp (Y'.proj.pullback U))).apply
            (c.coords.map (Y'.total.restrict inf_le_left)) := by
  obtain ⟨A, hA, hY, h, hP⟩ := Y.exists_atlas
  refine ⟨Y.withAtlas hA hY h, Y.exists_isometry_withAtlas hA hY h, fun c hc c' hc' => ?_⟩
  let D : Opens Y.total.space := c.domain ⊓ c'.domain
  let U : Opens S.space := ⟨Y.proj '' D, (hA c hc).isOpen_image D.2 inter_subset_left⟩
  exact ⟨U, fun y hy => ⟨y, hy, rfl⟩, fun _ h => h, LineChart.existsUnique_isometry (hA c hc)
    inf_le_left inf_le_right (fun y hy => (Y.withAtlas hA hY h).isometricAt c hc c' hc' y hy.1 hy.2)
      (hP c hc c' hc') _ fun _ h => h⟩

end Charts

section Isometries

/-- Isometries send points with the same parameters to points with the same parameters. -/
theorem proj_eq_of_proj_eq {S S' : Supermanifold.{u}} {f : Hom S' S} {Y' : LineFamily S'}
    {Y : LineFamily S} (φ : Isometry f Y' Y) {y z : Y'.total.space}
    (h : Y'.proj.toContinuousMap y = Y'.proj.toContinuousMap z) :
    Y.proj.toContinuousMap (φ.map.toContinuousMap y) =
      Y.proj.toContinuousMap (φ.map.toContinuousMap z) := by
  have e (y) : Y.proj (φ.map y) = f (Y'.proj y) :=
    congrArg (fun k : Hom Y'.total S => k y) φ.proj_comp
  exact (e y).trans ((congrArg f.toContinuousMap h).trans (e z).symm)

variable {S S' : Supermanifold.{0}} {f : Hom S' S} {Y' : LineFamily S'} {Y : LineFamily S}

/-- A morphism that is `(t, θ) ↦ (r t, s θ)` in charts is an isometry only if `r` is one and `s` is
one or minus one. -/
theorem eq_one_of_isometry (φ : Isometry f Y' Y) {c' : LineChart Y'.total} (hc' : c' ∈ Y'.atlas)
    {c : LineChart Y.total} (hc : c ∈ Y.atlas) {U : Opens Y'.total.space} (h : U ≤ c'.domain)
    (h' : U ≤ (c.pullback φ.map).domain) (hU : ∃ y, y ∈ U) {r s : ℝ}
    (ht : Y'.total.restrict h' (c.pullback φ.map).coords.time =
      r • Y'.total.restrict h c'.coords.time)
    (ho : Y'.total.restrict h' (c.pullback φ.map).coords.odd =
      s • Y'.total.restrict h c'.coords.odd) : r = 1 ∧ (s = 1 ∨ s = -1) :=
  let ⟨y, hy⟩ := hU
  (φ.isometricAt c' hc' c hc y (h hy) (h' hy)).eq_one (Y'.isOpenEmbedding c' hc') hy ht ho

/-- On a chart with connected fibres that is sent to another chart an isometry of families is, in
coordinates, exactly one isometry of the line that depends on the parameters. -/
theorem existsUnique_isometry (φ : Isometry f Y' Y) {c' : LineChart Y'.total} (hc' : c' ∈ Y'.atlas)
    {c : LineChart Y.total} (hc : c ∈ Y.atlas) (h : c'.domain ≤ (c.pullback φ.map).domain)
    (hP : ∀ s, IsPreconnected {y | y ∈ c'.domain ∧ Y'.proj.toContinuousMap y = s})
    {U : Opens S'.space} (hU : c'.domain ≤ Opens.comap Y'.proj.toContinuousMap U)
    (hU' : ∀ s ∈ U, ∃ y ∈ c'.domain, Y'.proj.toContinuousMap y = s) :
    ∃! g : LineIsometry (S'.functions U),
      (c.pullback φ.map).coords.map (Y'.total.restrict h) =
        (g.map ((Y'.total.restrict hU).comp (Y'.proj.pullback U))).apply
          (c'.coords.map (Y'.total.restrict le_rfl)) :=
  LineChart.existsUnique_isometry (Y'.isOpenEmbedding c' hc') le_rfl h
    (fun y hy => φ.isometricAt c' hc' c hc y hy (h hy)) hP hU hU'

variable (c : GlobalCoords Y) (c' : GlobalCoords Y')

/-- The isometries of products over a morphism of the parameters are the isometries of the line that
depend on the parameters. -/
theorem bijective_isometry : Function.Bijective (c.isometry c' f) := by
  refine ⟨fun g g' h => ?_, fun ⟨k, hk, hk'⟩ => ?_⟩
  · exact (c.existsUnique_eq_move c' (c.isometry c' f g)).unique rfl (congrArg Isometry.map h)
  · obtain ⟨g, rfl, -⟩ := c.existsUnique_eq_move c' ⟨k, hk, hk'⟩
    exact ⟨g, rfl⟩

/-- These isometries are `(t, θ) ↦ (a + t + η ε θ, η + ε θ)`. -/
theorem onGlobal_isometry (g : LineIsometry (S'.functions ⊤)) :
    (c.isometry c' f g).map.onGlobal c.coords.time = Y'.proj.onGlobal g.shift + c'.coords.time +
        Y'.proj.onGlobal g.translation * (Y'.proj.onGlobal g.sign * c'.coords.odd) ∧
      (c.isometry c' f g).map.onGlobal c.coords.odd =
        Y'.proj.onGlobal g.translation + Y'.proj.onGlobal g.sign * c'.coords.odd :=
  ⟨congrArg LinePoint.time (c.coords_move c' f g), congrArg LinePoint.odd (c.coords_move c' f g)⟩

/-- For an odd function `η` of the parameters there is the isometry `(t, θ) ↦ (t + η θ, η + θ)` over
the identity.  It fixes all points. -/
theorem exists_odd_translation {η : S.functions ⊤} (hη : (S.functions ⊤).parity η = -η) :
    ∃ φ : Isometry (.id S) Y Y,
      φ.map.onGlobal c.coords.time = c.coords.time + Y.proj.onGlobal η * c.coords.odd ∧
        φ.map.onGlobal c.coords.odd = Y.proj.onGlobal η + c.coords.odd ∧
          ∀ y, φ.map.toContinuousMap y = y := by
  let g : LineIsometry (S.functions ⊤) :=
    ⟨0, .ofParts 1 η (map_one _) (one_mul _) hη, map_zero _⟩
  have h := c.coords_move c (.id S) g
  refine ⟨c.isometry c (.id S) g, (congrArg LinePoint.time h).trans ?_,
    (congrArg LinePoint.odd h).trans ?_, fun y => c.ext (c.proj_move c _ _ y) ?_⟩
  · change Y.proj.onGlobal 0 + _ + _ * (Y.proj.onGlobal 1 * _) = _
    rw [map_zero, map_one, zero_add, one_mul]
    rfl
  · change _ + Y.proj.onGlobal 1 * _ = _
    rw [map_one, one_mul]
    rfl
  · exact (c.time_move c _ _ y).trans ((congrArg (· + _) (map_zero _)).trans (zero_add _))

end Isometries

section Examples

/-- The product of a superdomain with `ℝ^{1|1}` is a family: morphisms to it are given by a morphism
to the superdomain and a point of the line. -/
theorem exists_product {p : ℕ} (q : ℕ) (W : Opens (EuclideanSpace ℝ (Fin p))) :
    ∃ (Y : LineFamily (superDomain p q W)) (m₀ : LinePoint (Y.total.functions ⊤)),
      ∀ (T : Supermanifold.{0}) (f : Hom T (superDomain p q W)) (m : LinePoint (T.functions ⊤)),
        ∃! g : Hom T Y.total, Y.proj.comp g = f ∧ m₀.map g.onGlobal = m :=
  ⟨productLine q W, (productCoords q W).coords, fun _ => (productCoords q W).existsUnique_hom⟩

/-- The half-line with its coordinates is a family over the point. -/
theorem exists_time_pos : ∃ Y : LineFamily (superDomain 0 0 ⊤), ∃ c ∈ Y.atlas,
    (∃ y, y ∈ c.domain) ∧ ∀ y : c.domain, 0 < Y.total.evalAt y c.coords.time := by
  let V : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨{x | 0 < x 0}, isOpen_lt continuous_const
    (by fun_prop)⟩
  refine ⟨.ofDomain 0 (V := V) fun _ _ => trivial, _, rfl,
    ⟨(⟨WithLp.toLp 2 1, show (0 : ℝ) < 1 from one_pos⟩ : V), trivial⟩, fun y => ?_⟩
  exact y.1.2.trans_eq (evalAt_evenCoordinate y 0).symm

/-- The open sets of a family are families. -/
theorem exists_range_eq {S : Supermanifold.{u}} (Y : LineFamily S) (U : Opens Y.total.space) :
    ∃ (Y' : LineFamily S) (φ : Isometry (.id S) Y' Y),
      Topology.IsOpenEmbedding φ.map.toContinuousMap ∧ range φ.map.toContinuousMap = U :=
  ⟨Y.sub U, Y.subIncl U, U.2.isOpenEmbedding_subtypeVal, Subtype.range_coe⟩

variable {S : Supermanifold.{0}} {Y : LineFamily S} (c : GlobalCoords Y)

/-- The quotient of a product by the powers of an isometry that moves the time forward is a family
of circles. -/
theorem exists_quotient (g : LineIsometry (S.functions ⊤)) (hg : ∀ s, 0 < GlobalCoords.length g s) :
    ∃ (Z : LineFamily S) (π : Isometry (.id S) Y Z), Function.Surjective π.map.toContinuousMap ∧
      π.map.comp (c.isometry c (.id S) g).map = π.map ∧ ∀ x y,
        π.map.toContinuousMap x = π.map.toContinuousMap y ↔
          ∃ n : ℤ, (c.isometry c (.id S) (g ^ n)).map.toContinuousMap x = y := by
  refine ⟨c.circle g hg, Y.toQuotient _ _ _ _, (c.circleCovering g hg).surjective_proj, ?_,
    (c.circleCovering g hg).proj_eq_iff⟩
  exact (congrArg (fun k => (c.circleCovering g hg).toQuotient.comp (c.move c (.id S) k))
    (zpow_one g).symm).trans ((c.circleCovering g hg).toQuotient_comp_act (.ofAdd 1))

/-- The circle of length `ℓ`, with the odd coordinate multiplied by `ε` after one turn. -/
noncomputable def circle {ℓ : ℝ} (hℓ : 0 < ℓ) (ε : ℤˣ) : LineFamily (superDomain 0 0 ⊤) :=
  (productCoords 0 ⊤).spinCircle hℓ ε

/-- There are families with a compact fibre. -/
theorem exists_compactSpace : ∃ Y : LineFamily (superDomain 0 0 ⊤),
    CompactSpace Y.total.space ∧ Nonempty Y.total.space :=
  ⟨circle one_pos 1, inferInstanceAs (CompactSpace ((⊤ : Opens (EuclideanSpace ℝ (Fin 0))) ×
    AddCircle (1 : ℝ))), ⟨(⟨0, trivial⟩, 0)⟩⟩

/-- There is no isometry from a circle on which the odd coordinate changes its sign to a circle on
which it does not. -/
theorem isEmpty_isometry {ℓ ℓ' : ℝ} (hℓ : 0 < ℓ) (hℓ' : 0 < ℓ') (f) :
    IsEmpty (Isometry f (circle hℓ (-1)) (circle hℓ' 1)) := by
  have : ConnectedSpace (superDomain 0 0 ⊤).space :=
    isConnected_iff_connectedSpace.1 (isConnected_univ (α := EuclideanSpace ℝ (Fin 0)))
  obtain ⟨a, ha⟩ := (productCoords 0 ⊤).exists_isOddCoordinate_spinCircle rfl hℓ'
  exact ⟨fun φ => (productCoords 0 ⊤).not_isOddCoordinate_spinCircle rfl hℓ _ (ha.pullback rfl φ)⟩

/-- Over the circle `ℝ/ℤ` there is a family whose monodromy changes the sign of the odd coordinate.
Its pullback to the line is a product, but the family is not. -/
theorem exists_monodromy : ∃ (Z : LineFamily integerTranslations.quotient)
    (φ : Isometry integerTranslations.toQuotient (productLine 0 ⊤) Z),
    φ.map.comp ((productCoords 0 ⊤).isometry (productCoords 0 ⊤) (lineTranslation 1)
      (constantIsometry _ (1, -1))).map = φ.map ∧ Function.Surjective φ.map.toContinuousMap ∧
        IsEmpty (GlobalCoords Z) := by
  let c := productCoords 0 (⊤ : Opens (EuclideanSpace ℝ (Fin 1)))
  let χ := zpowersHom ℤˣ (-1)
  have hχ : χ (.ofAdd 1) = -1 := zpow_one _
  have : ConnectedSpace realLine.space :=
    isConnected_iff_connectedSpace.1 (isConnected_univ (α := EuclideanSpace ℝ (Fin 1)))
  refine ⟨c.flat integerTranslations χ, LineFamily.toQuotient _ _ _ _ _, ?_,
    (c.flatCovering integerTranslations χ).surjective_proj,
    c.isEmpty_globalCoords_flat rfl integerTranslations hχ⟩
  refine (congrArg (Hom.comp _) ?_).trans
    ((c.flatCovering integerTranslations χ).toQuotient_comp_act (.ofAdd 1))
  exact (congrArg₂ (fun r ε => c.move c (lineTranslation r) (constantIsometry _ (1, ε)))
    Int.cast_one hχ).symm

end Examples

end Supermanifold.LineFamilyTests
