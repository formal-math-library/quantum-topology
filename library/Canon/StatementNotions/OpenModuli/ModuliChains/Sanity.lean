/-
Tests for the category of chains on the moduli spaces of open surfaces.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.SingleInterval
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Branes
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Invariants
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Morphisms
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.SimplyConnected
import Canon.Models.FurtherNotions.HalfDiscClasses
import Canon.Models.StatementNotions.OpenModuli.DiscMorphisms
import Canon.StatementNotions.OpenModuli.ModuliChains
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Existence
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Sections

/-!
# Tests for the category of chains on the moduli spaces of open surfaces

* The objects are the boundary types.
* The identity is the thinnest strip, and longer strips differ from it.
* Composition glues surfaces, and strips that rename boundaries compose as the renamings do.
* The square of two families over intervals is cut into two triangles.
* Gluing strips adds their lengths, and gluing a strip to a half-disc enlarges it, which is a
  change unless the half-disc has no incoming boundary.
* The square of the closed unit disc is zero if and only if the power of the determinant lines is
  odd.
* An interval is the only open boundary of a surface if and only if both ends of it lie on the same
  D-brane.
* A map of D-branes gives a functor, which relabels surfaces.
-/

noncomputable section

namespace StatementNotions.OpenModuli.ModuliChainsSanity

universe u

open CategoryTheory ChainFactorization ModuliChains

/-- The objects are the boundary types. -/
theorem bijective_boundary (K : Type u) (d : ℤ) (L : Type u) :
    Function.Bijective (boundary (K := K) (d := d) (L := L)) :=
  ⟨fun ⟨_⟩ ⟨_⟩ h => congrArg mk h, fun α => ⟨⟨α⟩, rfl⟩⟩

variable {L K : Type u} [Field K] [CharZero K] {d e e' : ℤ} {X Y Z : ModuliChains K d L}

/-- The identity is the chain of any thinnest strips. -/
theorem surface_eq_id {x : TwistedSimplex (coefficients X X) 0 0}
    (h : x.IsStrip (.refl X.boundary.1)) : surface x = 𝟙 X :=
  SurfaceChains.surfaceChain_eq_strips h

/-- Longer strips are not the identity. -/
theorem exists_surface_ne_id (hX : X.boundary.1.numOpen ≠ 0) :
    ∃ x : TwistedSimplex (coefficients X X) 0 0, surface x ≠ 𝟙 X := by
  obtain ⟨x, hx, hl⟩ := exists_isLongStrip K d X.boundary
  exact ⟨_, SurfaceChains.surfaceChain_ne_strips hx hl ⟨0, Nat.pos_of_ne_zero hX⟩⟩

/-- Composition glues surfaces. -/
theorem surface_comp_surface {x : TwistedSimplex (coefficients X Y) 0 e}
    {y : TwistedSimplex (coefficients Y Z) 0 e'}
    {z : TwistedSimplex (coefficients X Z) 0 (e' + e)} (h : y.IsComposite x z) :
    surface x ≫ surface y = surface z :=
  SurfaceChains.comp_surfaceChain h

/-- Composition of two families over intervals.  Their square is cut into two triangles, and the
line of the later surfaces changes places with the interval of the earlier ones. -/
theorem surface_comp_surface_of_interval {x : TwistedSimplex (coefficients X Y) 1 e}
    {y : TwistedSimplex (coefficients Y Z) 1 e'}
    {z z' : TwistedSimplex (coefficients X Z) 2 (e' + e)}
    (h : (y.comap (Fin.predAbove 1)).IsComposite (x.comap (Fin.predAbove 0)) z)
    (h' : (y.comap (Fin.predAbove 0)).IsComposite (x.comap (Fin.predAbove 1)) z') :
    surface x ≫ surface y = ((e'.negOnePow : ℤ) : K) • (surfaceChain z - surfaceChain z') :=
  SurfaceChains.comp_surfaceChain_one_one h h'

/-- Strips that rename boundaries compose as the renamings do. -/
theorem surface_comp_surface_of_isStrip {f : BoundaryIso X.boundary.1 Y.boundary.1}
    {g : BoundaryIso Y.boundary.1 Z.boundary.1}
    {x : TwistedSimplex (coefficients X Y) 0 0}
    {y : TwistedSimplex (coefficients Y Z) 0 0}
    {z : TwistedSimplex (coefficients X Z) 0 0} (hx : x.IsStrip f) (hy : y.IsStrip g)
    (hz : z.IsStrip (f.trans g)) : surface x ≫ surface y = surface z := by
  rw [surface, surface, surface, SurfaceChains.surfaceChain_eq_strips hx,
    SurfaceChains.surfaceChain_eq_strips hy, SurfaceChains.surfaceChain_eq_strips hz]
  exact SurfaceChains.strips_comp_strips f g

/-- Gluing two discs along one boundary. -/
theorem discHom_comp_discHom {D : SurfaceFamily X.boundary.1 Y.boundary.1 0}
    {D' : SurfaceFamily Y.boundary.1 Z.boundary.1 0}
    {D'' : SurfaceFamily X.boundary.1 Z.boundary.1 0}
    (hD : SimplyConnectedSpace D.carrier) (hD' : SimplyConnectedSpace D'.carrier)
    (hD'' : SimplyConnectedSpace D''.carrier) (hY : Y.boundary.1.numOpen = 1)
    (hZ : Z.boundary.1.numOpen ≤ 1) {i j} (h : D.IsComposite D' D'' i j) :
    discHom D hD hY.le ≫ discHom D' hD' hZ = discHom D'' hD'' hZ := by
  have : SimplyConnectedSpace D.toOpenClosed.carrier := hD
  have : SimplyConnectedSpace D'.toOpenClosed.carrier := hD'
  have : SimplyConnectedSpace D''.toOpenClosed.carrier := hD''
  exact SurfaceChains.comp_disc hY hZ (OpenClosedFamily.isComposite_toOpen_iff.1 h)

/-- Discs are the same morphism if and only if they are isomorphic. -/
theorem discHom_eq_discHom_iff {D D' : SurfaceFamily X.boundary.1 Y.boundary.1 0}
    (hD : SimplyConnectedSpace D.carrier) (hD' : SimplyConnectedSpace D'.carrier)
    (h : Y.boundary.1.numOpen ≤ 1) : discHom D hD h = discHom D' hD' h ↔ ∃ φ, D.IsIso D' φ := by
  have : SimplyConnectedSpace D.toOpenClosed.carrier := hD
  have : SimplyConnectedSpace D'.toOpenClosed.carrier := hD'
  exact (SurfaceChains.disc_eq_disc_iff h).trans
    (exists_congr fun _ => OpenClosedFamily.isIso_toOpen_iff.symm)

/-- The thinnest strip is the identity. -/
theorem discHom_eq_id {D : SurfaceFamily X.boundary.1 X.boundary.1 0}
    (hD : SimplyConnectedSpace D.carrier) (hX : X.boundary.1.numOpen = 1)
    (h : SurfaceFamily.IsStrip (.refl _) D) : discHom D hD hX.le = 𝟙 X := by
  have : SimplyConnectedSpace D.toOpenClosed.carrier := hD
  have hs := exists_isStrip_mk (K := K) (d := d) (X := D.toOpenClosed) h
  exact SurfaceChains.disc_eq_strips (x := ⟨D.toOpenClosed, hs.choose⟩) hX hs.choose_spec

/-- The strip of length `0` is the identity. -/
theorem stripHom_one (s t : L) : stripHom K d s t 1 le_rfl = 𝟙 (interval K d s t) :=
  discHom_eq_id _ rfl (isStrip_strip s t 0)

/-- Gluing strips adds their lengths. -/
theorem stripHom_comp_stripHom (s t : L) {R R' : ℝ} (hR : 1 ≤ R) (hR' : 1 ≤ R') :
    stripHom K d s t R hR ≫ stripHom K d s t R' hR' =
      stripHom K d s t (R * R') (one_le_mul_of_one_le_of_one_le hR hR') :=
  discHom_comp_discHom _ _ _ rfl _ (isComposite_strip hR hR' 0)

/-- Strips of different lengths differ. -/
theorem stripHom_eq_stripHom_iff (s t : L) {R R' : ℝ} (hR : 1 ≤ R) (hR' : 1 ≤ R') :
    stripHom K d s t R hR = stripHom K d s t R' hR' ↔ R = R' :=
  (discHom_eq_discHom_iff _ _ _).trans ⟨fun ⟨_, h⟩ => eq_of_isIso_strip h, fun h => by
    subst h
    exact ⟨_, .refl _⟩⟩

/-- A strip that is glued to a half-disc enlarges it. -/
theorem halfDiscHom_comp_stripHom {k : ℕ} (a : Fin (k + 1) → L) (D : HalfDiscs k) {R : ℝ}
    (hR : 1 ≤ R) : halfDiscHom K d a D ≫ stripHom K d _ _ R hR =
      halfDiscHom K d a (D.enlarge hR) :=
  discHom_comp_discHom _ _ _ rfl _
    (D.isComposite_strip hR (α := (intervals K d a).boundary.1) rfl a _ _ 0)

/-- Half-discs are the same morphism if and only if they are similar. -/
theorem halfDiscHom_eq_halfDiscHom_iff {k : ℕ} (a : Fin (k + 1) → L) (D D' : HalfDiscs k) :
    halfDiscHom K d a D = halfDiscHom K d a D' ↔
      ∃ (r : ℝ) (hr : 0 < r), D' = FurtherNotions.HalfDiscClasses.dilate D hr :=
  (discHom_eq_discHom_iff _ _ _).trans FurtherNotions.HalfDiscClasses.exists_isIso_iff

/-- A half-disc with incoming boundaries changes if a strip of positive length is glued to it.  So
strips of different lengths have to be different morphisms. -/
theorem halfDiscHom_comp_stripHom_ne {k : ℕ} (a : Fin (k + 1) → L) (D : HalfDiscs k) (i : Fin k)
    {R : ℝ} (hR : 1 < R) :
    halfDiscHom K d a D ≫ stripHom K d _ _ R hR.le ≠ halfDiscHom K d a D := fun h => by
  rw [halfDiscHom_comp_stripHom, eq_comm, halfDiscHom_eq_halfDiscHom_iff] at h
  obtain ⟨r, hr, h⟩ := h
  exact FurtherNotions.HalfDiscClasses.enlarge_ne_dilate D hr hR i h

/-- A half-disc without incoming boundaries remains the same. -/
theorem halfDiscHom_comp_stripHom_of_empty (a : Fin 1 → L) (D : HalfDiscs 0) {R : ℝ} (hR : 1 ≤ R) :
    halfDiscHom K d a D ≫ stripHom K d _ _ R hR = halfDiscHom K d a D :=
  (halfDiscHom_comp_stripHom a D hR).trans
    ((discHom_eq_discHom_iff _ _ _).2 ⟨_, HalfDiscs.isIso_scale _ _ a _ _ 0⟩)

/-- The square of a disc without open boundaries is zero if and only if the power of the determinant
lines is odd. -/
theorem surface_comp_self_eq_zero_iff (hX : X.boundary = .empty L)
    {x : TwistedSimplex (coefficients X X) 0 e} (hx : SimplyConnectedSpace x.1.carrier)
    (hs : x.2 ≠ 0) : surface x ≫ surface x = (0 : SurfaceChains (coefficients X X)) ↔ Odd d :=
  SurfaceChains.comp_surfaceChain_self_eq_zero_iff hX hs

omit [CharZero K] in
/-- A disc with `k` outgoing boundaries has the degree `d * (1 - k)`. -/
theorem degree_eq_of_simplyConnected {n : ℕ} {x : TwistedSimplex (coefficients X Y) n e}
    (hx : SimplyConnectedSpace x.1.carrier) (hs : x.2 ≠ 0) :
    e = d * (1 - Y.boundary.1.numOpen) :=
  by_contra fun h => hs (Subtype.ext (x.2.2 fun he => h (he.trans
    (congrArg (d * ·) x.1.degree_of_simplyConnected))))

variable (K d L) in
omit [CharZero K] in
/-- The closed unit disc. -/
theorem exists_closedDisc [Nonempty L] : ∃ (X : ModuliChains K d L) (e : ℤ)
    (x : TwistedSimplex (coefficients X X) 0 e),
      X.boundary = .empty L ∧ SimplyConnectedSpace x.1.carrier ∧ x.2 ≠ 0 := by
  obtain ⟨D, hD⟩ := exists_disc L 0
  obtain ⟨s, hs⟩ := TwistedSimplex.exists_ne_zero K d
    (SurfaceFamily.toOpenClosed (α := .empty L) (β := .empty L) D)
  exact ⟨⟨.empty L⟩, _, ⟨_, s⟩, rfl, hD, hs⟩

variable (K d) in
/-- An interval is the only open boundary of a surface if and only if both ends of it lie on the
same D-brane. -/
theorem nontrivial_hom_empty_iff (p q : L) :
    Nontrivial ((⟨⟨.interval p q, rfl⟩⟩ : ModuliChains K d L) ⟶ ⟨.empty L⟩) ↔ p = q :=
  FurtherNotions.OpenClosedModuli.nontrivial_surfaceChains_interval_iff K d p q

/-- The functor that a map `f` of D-branes gives applies `f` to the D-branes of boundaries and
surfaces. -/
theorem mapBranes_map_surface {L' : Type u} (f : L → L') {n : ℕ}
    (x : TwistedSimplex (coefficients X Y) n e) : (mapBranes f).map (surface x) =
      surface (X := ⟨⟨⟨_, _, f ∘ X.boundary.1.src, f ∘ X.boundary.1.tgt⟩, X.boundary.2⟩⟩)
        (Y := ⟨⟨⟨_, _, f ∘ Y.boundary.1.src, f ∘ Y.boundary.1.tgt⟩, Y.boundary.2⟩⟩)
        (TwistedSimplex.mapBranes f x) :=
  SurfaceChains.mapBranes_surfaceChain f x

end StatementNotions.OpenModuli.ModuliChainsSanity

end
