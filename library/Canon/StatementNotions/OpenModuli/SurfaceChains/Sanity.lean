/-
Tests for the gluing of sections of the determinant lines.
-/
import Canon.Lemmas.RefinedNotions.DetGluing.Associative
import Canon.Lemmas.RelativeCohomology.TripleExact
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Sections
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.SimplyConnected
import Canon.Lemmas.RefinedNotions.DeterminantSequence.Gluing
import Canon.Lemmas.RefinedNotions.DeterminantSequence.Uniqueness

/-!
# Gluing of sections of the determinant lines: tests

* The cohomology groups of a glued pair of spaces and its pieces form an exact sequence.
* Composites: gluing is an isomorphism `det Σ₂ ⊗ det Σ₁ → det (Σ₂ ∘ Σ₁)`.  It is associative and
  natural, and strips are units.
* Disjoint unions: gluing is an isomorphism `det Σ₁ ⊗ det Σ₂ → det (Σ₁ ∐ Σ₂)`, and the exchange of
  the two factors changes it by a sign.
* Both: composites of disjoint unions are disjoint unions of composites, and the sections differ by
  the sign of an exchange.
* Agreement with the source: after one rescaling of the line of each surface, the isomorphism for
  composites is the one that the Mayer–Vietoris sequence gives, for which the diagram of three
  composable surfaces commutes, and that for disjoint unions is the one of the sum of the
  cohomology groups.
* The order of the pieces: the sign of an exchange is that of a rescaling of the sections.
* The source's own definition: sections are multiplied by the determinant of the exact sequence.
-/

namespace StatementNotions.OpenModuli.SurfaceChainsSanity

open AlgebraicTopology CategoryTheory ChainFactorization Function Opposite Set TensorProduct
  TwistedSimplex

universe u

section Sequence

variable {S T Z : Type u} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Z] {A : Set S}
  {B : Set T} {C : Set Z} {f : C(S, Z)} {g : C(T, Z)} (h : IsPairGluing A B C f g) {n : ℕ}

include h

/-- Extension by zero is a map. -/
theorem existsUnique_isExtension (hn : n < 2) (x : relativeCohomology ℤ S ℤ A n) :
    ∃! z : relativeCohomology ℤ Z ℤ C n, IsExtension f g x z := by
  obtain ⟨w, rfl⟩ := (h.bijective_map_left n hn).2 x
  refine ⟨_, ⟨_, w, rfl, rfl⟩, ?_⟩
  rintro _ ⟨_, w', hw, rfl⟩
  rw [(h.bijective_map_left n hn).1 hw]

/-- The connecting map is one. -/
theorem existsUnique_isConnecting (y : relativeCohomology ℤ T ℤ B 0) :
    ∃! x : relativeCohomology ℤ S ℤ A 1, IsConnecting f g C y x := by
  obtain ⟨w, rfl⟩ := (h.bijective_map_toUnion 0 two_pos).2 y
  refine ⟨_, ⟨_, h.mapsTo_left, _, w, fun _ => rfl, rfl, rfl⟩, ?_⟩
  rintro _ ⟨g', _, _, w', hg, hw, rfl⟩
  obtain rfl : g' = toUnion C g := ContinuousMap.ext fun y => Subtype.ext (hg y)
  rw [(h.bijective_map_toUnion 0 two_pos).1 hw]

omit h in
/-- The sequence is exact at the group of `(S, A)` of degree `0`. -/
theorem eq_zero_of_isExtension {x : relativeCohomology ℤ S ℤ A 0}
    (hx : IsExtension f g x (0 : relativeCohomology ℤ Z ℤ C 0)) : x = 0 := by
  obtain ⟨_, w, rfl, hw⟩ := hx
  have : w = 0 := (relH0Equiv _).map_eq_zero_iff.1 (Subtype.ext (Subtype.ext (funext fun z =>
    congrArg (fun c : relFunctions C => c.1 z) ((relH0Equiv_map w).symm.trans
      (congrArg (fun c => (relH0Equiv C c).1) hw)))))
  rw [this, map_zero]

/-- The sequence is exact at the groups of `(Z, C)`. -/
theorem isRestriction_zero_iff (hn : n < 2) {z : relativeCohomology ℤ Z ℤ C n} :
    IsRestriction g z (0 : relativeCohomology ℤ T ℤ B n) ↔
      ∃ x : relativeCohomology ℤ S ℤ A n, IsExtension f g x z := by
  constructor
  · rintro ⟨_, hz⟩
    rw [← h.map_toUnion_map,
      ← map_zero (relativeCohomology.map ℤ ℤ n (toUnion C g) h.mapsTo_toUnion)] at hz
    obtain ⟨w, hw⟩ := relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero ℤ ℤ n _ _ z
      ((h.bijective_map_toUnion n hn).1 hz)
    exact ⟨_, h.mapsTo_left, w, rfl, hw⟩
  · rintro ⟨_, _, w, rfl, rfl⟩
    refine ⟨h.mapsTo_right, ?_⟩
    exact (h.map_toUnion_map n _).symm.trans ((congrArg _
      (relativeCohomology.map_restrict_map_id ℤ ℤ n _ _ w)).trans (map_zero _))

/-- The sequence is exact at the group of `(T, B)` of degree `0`. -/
theorem isConnecting_zero_iff {y : relativeCohomology ℤ T ℤ B 0} :
    IsConnecting f g C y (0 : relativeCohomology ℤ S ℤ A 1) ↔
      ∃ z : relativeCohomology ℤ Z ℤ C 0, IsRestriction g z y := by
  constructor
  · rintro ⟨g', _, _, w, hg, rfl, hx⟩
    obtain rfl : g' = toUnion C g := ContinuousMap.ext fun y => Subtype.ext (hg y)
    obtain ⟨z, rfl⟩ := relativeCohomology.exists_map_restrict_eq_of_connecting_eq_zero ℤ ℤ 0
      subset_union_left (mapsTo_preimage _ _) w
      ((h.bijective_map_left 1 one_lt_two).1 (hx.trans (map_zero _).symm))
    exact ⟨z, h.mapsTo_right, (h.map_toUnion_map 0 z).symm⟩
  · rintro ⟨z, _, rfl⟩
    exact ⟨toUnion C g, h.mapsTo_left, h.mapsTo_toUnion, _, fun _ => rfl, h.map_toUnion_map 0 z,
      (congrArg _ (relativeCohomology.connecting_map_restrict ℤ ℤ 0 _ z)).trans (map_zero _)⟩

/-- The sequence is exact at the group of `(S, A)` of degree `1`. -/
theorem isExtension_zero_iff {x : relativeCohomology ℤ S ℤ A 1} :
    IsExtension f g x (0 : relativeCohomology ℤ Z ℤ C 1) ↔
      ∃ y : relativeCohomology ℤ T ℤ B 0, IsConnecting f g C y x := by
  constructor
  · rintro ⟨_, w, rfl, hw⟩
    obtain ⟨v, rfl⟩ := relativeCohomology.exists_connecting_eq_of_map_id_eq_zero ℤ ℤ 0 _ w hw
    exact ⟨_, toUnion C g, h.mapsTo_left, h.mapsTo_toUnion, v, fun _ => rfl, rfl, rfl⟩
  · rintro ⟨_, _, _, _, w, _, _, rfl⟩
    exact ⟨h.mapsTo_left, _, rfl, relativeCohomology.map_id_connecting ℤ ℤ 0 _ w⟩

/-- The sequence is exact at the group of `(T, B)` of degree `1`. -/
theorem exists_isRestriction (y : relativeCohomology ℤ T ℤ B 1) :
    ∃ z : relativeCohomology ℤ Z ℤ C 1, IsRestriction g z y := by
  obtain ⟨c, hc⟩ := Submodule.mkQ_surjective _ (relH1Equiv B y)
  obtain ⟨c, rfl⟩ := h.isShortExact.surjective₁ c
  obtain ⟨z, hz⟩ := (relH1Equiv C).surjective (Submodule.mkQ _ c)
  exact ⟨z, h.mapsTo_right, (relH1Equiv B).injective ((relH1Equiv_map hz.symm).symm.trans hc)⟩

end Sequence

variable {L K : Type u} [CommRing K] {d e e' e'' : ℤ} {m n : ℕ} {α α' β β' γ δ : OpenBoundary L}

variable (K d) in
/-- The determinant line over a family of surfaces. -/
noncomputable abbrev Line (X : OpenClosedFamily α.1 β.1 n) : ModuleCat K :=
  (detSystem K d α.1 β.1).obj (op X.simplex) (d * X.degree)

/-- The surfaces of a glued simplex consist of those of its two pieces. -/
theorem mem_range_or_mem_range {γ' δ' : OpenBoundary L} {x : TwistedSimplex (det K d α α') n e}
    {y : TwistedSimplex (det K d β β') n e'} {z : TwistedSimplex (det K d γ' δ') n e''} {i j}
    (h : IsGlued x y z i j) (b) (p : z.1.carrier) : p ∈ Set.range (i b) ∨ p ∈ Set.range (j b) := by
  cases h with
  | composite h _ => exact h.mem_range b p
  | union h _ => exact (h.mem_range b p).symm

section Composites

variable {X : OpenClosedFamily α.1 β.1 n} {Y : OpenClosedFamily β.1 γ.1 n}
  {Z : OpenClosedFamily α.1 γ.1 n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
  {j : ExtendedSimplex n → Y.carrier → Z.carrier}

/-- Two sections over composable surfaces are glued to one section over their composite. -/
theorem existsUnique_composite (h : OpenClosedFamily.IsComposite X Y Z i j)
    (s : (detSystem K d α.1 β.1).obj (op X.simplex) e)
    (t : (detSystem K d β.1 γ.1).obj (op Y.simplex) e') :
    ∃! u : (detSystem K d α.1 γ.1).obj (op Z.simplex) (e' + e), IsGlued ⟨X, s⟩ ⟨Y, t⟩ ⟨Z, u⟩ i j :=
  (existsUnique_congr fun _ => isGlued_composite_iff h).2
    (existsUnique_glues (OpenClosedFamily.isComposite_toOpen_iff.2 h).isPieces rfl s t)

/-- The determinant line of a composite is the tensor product of the lines of its parts. -/
theorem exists_tensorEquiv_composite (h : OpenClosedFamily.IsComposite X Y Z i j) :
    ∃ φ : Line K d Y ⊗[K] Line K d X ≃ₗ[K] Line K d Z,
      ∀ (s : Line K d X) (t : Line K d Y) (u : Line K d Z),
        IsGlued ⟨X, s⟩ ⟨Y, t⟩ ⟨Z, u⟩ i j ↔ φ (t ⊗ₜ s) = u :=
  (exists_tensorEquiv (OpenClosedFamily.isComposite_toOpen_iff.2 h).isPieces).imp
    fun _ H s t u => (isGlued_composite_iff h).trans (H s t u)

/-- The product of sections that are not zero is not zero. -/
theorem composite_ne_zero [NoZeroDivisors K] {x : TwistedSimplex (det K d α β) n e}
    {y : TwistedSimplex (det K d β γ) n e'} {z : TwistedSimplex (det K d α γ) n e''} {i j}
    (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) (h : IsGlued x y z i j) : z.2 ≠ 0 :=
  ne_zero_of_glues hx hy h.glues

/-- Composable simplices can be glued. -/
theorem exists_isComposite (y : TwistedSimplex (det K d β γ) n e)
    (x : TwistedSimplex (det K d α β) n e') : ∃ z, y.IsComposite x z :=
  (isCompatible_isComposite (K := K) (d := d) α β γ).1 y x

/-- Simplices glued from isomorphic ones are isomorphic, and gluing commutes with pullbacks. -/
theorem composite_map {θ : Fin (m + 1) → Fin (n + 1)} {x : TwistedSimplex (det K d α β) m e}
    {y : TwistedSimplex (det K d β γ) m e'} {x' : TwistedSimplex (det K d α β) n e}
    {y' : TwistedSimplex (det K d β γ) n e'} {z z'} (hz : y.IsComposite x z)
    (hz' : y'.IsComposite x' z') (hx : x.IsIso (x'.comap θ)) (hy : y.IsIso (y'.comap θ)) :
    z.IsIso (z'.comap θ) :=
  hz.isIso_comap hz' hx hy

/-- Gluing is associative. -/
theorem composite_assoc {e₁ e₂ e₃ : ℤ} {x : TwistedSimplex (det K d α β) n e₁}
    {y : TwistedSimplex (det K d β γ) n e₂} {z : TwistedSimplex (det K d γ δ) n e₃} {v w t}
    (hv : y.IsComposite x v) (hw : z.IsComposite y w) (ht : z.IsComposite v t) :
    ∃ i j, OpenClosedFamily.IsComposite x.1 w.1 t.1 i j ∧ IsGlued x w t i j := by
  obtain ⟨i, j, hv, gv⟩ := hv
  obtain ⟨p, q, hw, gw⟩ := hw
  obtain ⟨k, l, ht, gt⟩ := ht
  obtain ⟨m, h, h1, h2⟩ := (OpenClosedFamily.isComposite_toOpen_iff.2 hv).assoc
    (OpenClosedFamily.isComposite_toOpen_iff.2 ht) (OpenClosedFamily.isComposite_toOpen_iff.2 hw)
  have h := OpenClosedFamily.isComposite_toOpen_iff.1 h
  exact ⟨_, m, h, (isGlued_composite_iff h).2
    (glues_assoc hv ht hw h h1 h2 gv.glues gt.glues gw.glues)⟩

/-- The thinnest strips with the section `1` are units: gluing them to the outgoing boundaries does
not change a section. -/
theorem composite_strip {x : TwistedSimplex (det K d α β) n e}
    {s : TwistedSimplex (det K d β β) n 0} (hs : s.IsStrip (.refl β.1)) {j}
    (h : OpenClosedFamily.IsComposite x.1 s.1 x.1 (fun _ p => p) j) :
    IsGlued x s x (fun _ p => p) j :=
  (isGlued_composite_iff h).2 (glues_strip_right hs h)

/-- Gluing the thinnest strips to the incoming boundaries does not change a section either. -/
theorem strip_composite {x : TwistedSimplex (det K d α β) n e}
    {s : TwistedSimplex (det K d α α) n 0} (hs : s.IsStrip (.refl α.1)) {j}
    (h : OpenClosedFamily.IsComposite s.1 x.1 x.1 j (fun _ p => p)) :
    IsGlued s x x j (fun _ p => p) :=
  (isGlued_composite_iff h).2 (glues_strip_left hs h)

variable (K d) in
/-- Two of these strips, with the section `1`, are glued to one, and this section is not zero. -/
theorem exists_isGlued_strips [Nontrivial K] (α : OpenBoundary L) (n : ℕ) :
    ∃ (s : TwistedSimplex (det K d α α) n 0) (j : _), s.IsStrip (.refl α.1) ∧ s.2 ≠ 0 ∧
      IsGlued s s s (fun _ p => p) j := by
  obtain ⟨s, hs⟩ := exists_isStrip K d n (.refl α.1)
  have h : SurfaceFamily.IsStrip (.refl α.1) s.1.toOpen := hs.1
  obtain ⟨b, c, -⟩ := Orientation.isOne_toPair.2 h.isOne_one
  obtain ⟨j, hj⟩ := SurfaceFamily.exists_isComposite_refl_right h s.1.toOpen
  exact ⟨s, j, hs, fun h0 => one_ne_zero (((isStrip_iff b c).1 hs).2.symm.trans
    (congrArg (fun p => p.1 0 0 b c) (line_eq_zero_iff.2 h0))),
    composite_strip hs (OpenClosedFamily.isComposite_toOpen_iff.1 hj)⟩

end Composites

section Unions

/-- Simplices have disjoint unions. -/
theorem exists_isUnion (x : TwistedSimplex (det K d α α') n e)
    (y : TwistedSimplex (det K d β β') n e') : ∃ z, x.IsUnion y z :=
  (isCompatible_isUnion (K := K) (d := d) α α' β β').1 x y

/-- Composites of disjoint unions are disjoint unions of composites.  The section of the one is the
product of those of `x'`, `y'`, `x`, `y` in this order, the section of the other that of those of
`x'`, `x`, `y'`, `y`, so they differ by the sign of the exchange of `y'` and `x`. -/
theorem interchange {α'' β'' : OpenBoundary L} {a a' b b' : ℤ}
    {x : TwistedSimplex (det K d α α') n a} {x' : TwistedSimplex (det K d α' α'') n a'}
    {y : TwistedSimplex (det K d β β') n b} {y' : TwistedSimplex (det K d β' β'') n b'}
    {u u' t v w} (hu : x.IsUnion y u) (hu' : x'.IsUnion y' u') (ht : u'.IsComposite u t)
    (hv : x'.IsComposite x v) (hw : y'.IsComposite y w) :
    ∃ i j, OpenClosedFamily.IsUnion v.1 w.1 t.1 i j ∧
      IsGlued w v ⟨t.1, ((b' * a).negOnePow : ℤ) • t.2⟩ j i := by
  obtain ⟨_, _, hu, gu⟩ := hu
  obtain ⟨_, _, hu', gu'⟩ := hu'
  obtain ⟨_, _, ht, gt⟩ := ht
  obtain ⟨_, _, hv, gv⟩ := hv
  obtain ⟨_, _, hw, gw⟩ := hw
  have hu := OpenClosedFamily.isUnion_toOpen_iff.2 hu
  have hu' := OpenClosedFamily.isUnion_toOpen_iff.2 hu'
  have ht := OpenClosedFamily.isComposite_toOpen_iff.2 ht
  have hv := OpenClosedFamily.isComposite_toOpen_iff.2 hv
  have hw := OpenClosedFamily.isComposite_toOpen_iff.2 hw
  obtain ⟨i, j, h, h₁, h₂, h₃, h₄⟩ := hu.interchange hu' ht hv hw
  have h' := OpenClosedFamily.isUnion_toOpen_iff.1 h
  obtain ⟨ox, r, hx⟩ := x.exists_line_eq
  obtain ⟨ox', r', hx'⟩ := x'.exists_line_eq
  obtain ⟨oy, s, hy⟩ := y.exists_line_eq
  obtain ⟨oy', s', hy'⟩ := y'.exists_line_eq
  obtain ⟨ou, Hu, eu⟩ := exists_line_eq_of_glues gu.glues hy hx
  obtain ⟨ou', Hu', eu'⟩ := exists_line_eq_of_glues gu'.glues hy' hx'
  obtain ⟨ot, Ht, et⟩ := exists_line_eq_of_glues gt.glues eu eu'
  obtain ⟨ov, Hv, ev⟩ := exists_line_eq_of_glues gv.glues hx hx'
  obtain ⟨ow, Hw, ew⟩ := exists_line_eq_of_glues gw.glues hy hy'
  have H := (SurfaceFamily.detOrientationTheory L).interchange hu hu' ht hv hw h h₁ h₂ h₃ h₄ Hu Hu'
    Ht Hv Hw
  refine ⟨i, j, h', (isGlued_union_iff (z := ⟨t.1, ((b' * a).negOnePow : ℤ) • t.2⟩) h').2
    (glues_of_line_eq H ew ev ?_)⟩
  have h0 : r' * r * (s' * s) = 0 ∨
      b' * a = d * y'.1.toOpen.degree * (d * x.1.toOpen.degree) := by
    by_cases ha : a = d * x.1.degree
    · by_cases hb : b' = d * y'.1.degree
      · exact .inr (congrArg₂ (· * ·) (hb.trans (congrArg (d * ·) y'.1.degree_toOpen.symm))
          (ha.trans (congrArg (d * ·) x.1.degree_toOpen.symm)))
      · exact .inl (by rw [eq_zero_of_ne hy' hb, zero_mul, mul_zero])
    · exact .inl (by rw [eq_zero_of_ne hx ha, mul_zero, zero_mul])
  refine (map_zsmul (t.1.relativeEquiv (K := K) (d := d)) _ _).trans ?_
  refine (congrArg _ (et.trans (congrArg (· • _) (mul_mul_mul_comm r' s' r s)))).trans ?_
  exact (smul_smul_eq_of_eq_zero_or h0).trans (congrArg _ (power_ite ot _ _).symm)

variable {X : OpenClosedFamily α.1 α'.1 n} {Y : OpenClosedFamily β.1 β'.1 n}
  {Z : OpenClosedFamily (α.union β).1 (α'.union β').1 n}
  {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}

/-- The determinant line of a disjoint union is the tensor product of the lines of its parts. -/
theorem exists_tensorEquiv_union (h : OpenClosedFamily.IsUnion X Y Z i j) :
    ∃ φ : Line K d X ⊗[K] Line K d Y ≃ₗ[K] Line (α := α.union β) (β := α'.union β') K d Z,
      ∀ (s : Line K d X) (t : Line K d Y) (u : Line K d Z),
        IsGlued ⟨Y, t⟩ ⟨X, s⟩ ⟨Z, u⟩ j i ↔ φ (s ⊗ₜ t) = u :=
  (exists_tensorEquiv (α'' := α.union β) (β'' := α'.union β')
    (OpenClosedFamily.isUnion_toOpen_iff.2 h).isPieces).imp
    fun _ H s t u => (isGlued_union_iff h).trans (H t s u)

theorem isGlued_totalMap {γ γ' : OpenBoundary L} {X : OpenClosedFamily α.1 α'.1 n}
    {Y : OpenClosedFamily β.1 β'.1 n} {Z : OpenClosedFamily γ.1 γ'.1 n} {i j}
    (hi : X.IsEmbedding Z i) (hj : Y.IsEmbedding Z j) {o : X.toOpen.DetOrientation}
    {o' : Y.toOpen.DetOrientation} {o'' : Z.toOpen.DetOrientation}
    (H : SurfaceFamily.IsGlued i j o o' o'') :
    PairOrientation.IsGlued (totalMap hi.1.1) (totalMap hj.1.1) o o' o'' := by
  obtain ⟨f, g, hf, hg, H⟩ := H
  obtain rfl : f = totalMap hi.1.1 := ContinuousMap.ext hf
  obtain rfl : g = totalMap hj.1.1 := ContinuousMap.ext hg
  exact H

theorem apply_tmul_swap (h : OpenClosedFamily.IsUnion X Y Z i j)
    (P : IsPairGluing Y.outgoingPart X.outgoingPart Z.outgoingPart (totalMap h.right.1.1)
      (totalMap h.left.1.1))
    (Q : IsPairGluing X.outgoingPart Y.outgoingPart Z.outgoingPart (totalMap h.left.1.1)
      (totalMap h.right.1.1))
    {φ : surfaceLine K d X.outgoingPart ⊗[K] surfaceLine K d Y.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart}
    (hφ : surfaceLine.IsGluing (totalMap h.right.1.1) (totalMap h.left.1.1) φ)
    {ψ : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart}
    (hψ : surfaceLine.IsGluing (totalMap h.left.1.1) (totalMap h.right.1.1) ψ) (s t) :
    ψ (t ⊗ₜ s) = ((d * X.toOpen.degree * (d * Y.toOpen.degree)).negOnePow : ℤ) • φ (s ⊗ₜ t) := by
  have h' := OpenClosedFamily.isUnion_toOpen_iff.2 h
  let o := (nonempty_detOrientation X.toOpen).some
  let o' := (nonempty_detOrientation Y.toOpen).some
  have hs := (exists_eq_smul_power (X := X.toOpen) (X.relativeEquiv s) o).choose_spec
  have ht := (exists_eq_smul_power (X := Y.toOpen) (Y.relativeEquiv t) o').choose_spec
  have H := (h'.isPieces.exists_isGlued o' o).choose_spec
  have H' : SurfaceFamily.IsGlued i j o o' (if Even (Y.toOpen.degree * X.toOpen.degree) then
      (h'.isPieces.exists_isGlued o' o).choose else -(h'.isPieces.exists_isGlued o' o).choose) :=
    h'.isPieces_left.isGlued_iff.2 (by
      rw [apply_ite (SurfaceFamily.detEquiv _), SurfaceFamily.detEquiv_neg]
      exact (h'.isPieces.isGlued_iff.1 H).swap h'.isPieces_left)
  refine Z.relativeEquiv.injective ((OpenClosedFamily.relativeEquiv_apply_tmul Q hψ
    (isGlued_totalMap h.left h.right H') hs ht).trans ?_)
  rw [map_zsmul, OpenClosedFamily.relativeEquiv_apply_tmul P hφ (isGlued_totalMap h.right h.left H)
    ht hs]
  refine (congrArg _ (power_ite (X := Z) _ _ _)).trans ?_
  rw [mul_comm (d * _), smul_comm]
  exact congrArg₂ (· • ·) (mul_comm _ _) rfl

/-- For the other order of the pieces the exact sequence gives another isomorphism.  They differ by
the sign of graded lines. -/
theorem union_swap (h : OpenClosedFamily.IsUnion X Y Z i j) :
    ∃ ψ : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
        surfaceLine K d Z.outgoingPart,
      surfaceLine.IsGluing (totalMap h.left.1.1) (totalMap h.right.1.1) ψ ∧
        ∀ s t, ψ (t ⊗ₜ s) = ((d * X.degree * (d * Y.degree)).negOnePow : ℤ) •
          h.lineEquiv K d (s ⊗ₜ t) :=
  have P := (OpenClosedFamily.isUnion_toOpen_iff.2 h).isPairGluing
  have Q := P.symm fun y x e => h.ne y.1 x.2 y.2
    ((congrArg (i · x.2) (Prod.mk.inj e).1).trans (Prod.mk.inj e).2.symm)
  (Q.existsUnique_lineEquiv X.nonempty_res.some Y.nonempty_res.some Z.nonempty_res.some _
    (X.exists_relativeEquiv K d) (Y.exists_relativeEquiv K d)
    (Z.exists_relativeEquiv K d)).exists.imp fun _ hψ => ⟨hψ, fun s t =>
      (apply_tmul_swap h P Q (h.existsUnique_isGluing K d).choose_spec.1 hψ s t).trans
        (congrArg₂ (fun a b => ((d * a * (d * b)).negOnePow : ℤ) • _) X.degree_toOpen
          Y.degree_toOpen)⟩

/-- A disc without open and closed boundaries has a section of degree `d`. -/
theorem exists_disc_section [Nonempty L] [Nontrivial K] (d : ℤ) :
    ∃ x : TwistedSimplex (det K d (.empty L) (.empty L)) 0 d,
      SimplyConnectedSpace x.1.carrier ∧ x.2 ≠ 0 := by
  obtain ⟨X, hX, h1⟩ : ∃ X : OpenClosedFamily (OpenBoundary.empty L).1 (OpenBoundary.empty L).1 0,
      SimplyConnectedSpace X.carrier ∧ X.degree = 1 := by
    obtain ⟨D, hD⟩ := exists_disc L 0
    let X := SurfaceFamily.toOpenClosed (α := .empty L) (β := .empty L) D
    have : SimplyConnectedSpace X.carrier := hD
    obtain ⟨h, h'⟩ := X.finrank_cohomology_of_simplyConnected
    exact ⟨X, hD, by rw [OpenClosedFamily.degree, h, h']; rfl⟩
  obtain ⟨o⟩ := nonempty_detOrientation X.toOpen
  have key : ∀ e, d * X.degree = e → ∃ x : TwistedSimplex (det K d (.empty L) (.empty L)) 0 e,
      SimplyConnectedSpace x.1.carrier ∧ x.2 ≠ 0 := by
    rintro _ rfl
    exact ⟨⟨X, OpenClosedFamily.sectionEquiv K d o 1⟩, hX,
      (OpenClosedFamily.sectionEquiv K d o).map_ne_zero_iff.2 one_ne_zero⟩
  exact key d (by rw [h1, mul_one])

/-- The two orders give opposite sections of the union of two equal discs, if `d` is odd. -/
theorem exists_union_discs [Nonempty L] [IsDomain K] (hd : Odd d) :
    ∃ (x : TwistedSimplex (det K d (.empty L) (.empty L)) 0 d)
      (z : TwistedSimplex (det K d (.union (.empty L) (.empty L)) (.union (.empty L) (.empty L))) 0
        (d + d)) (i : _) (j : _), SimplyConnectedSpace x.1.carrier ∧
        OpenClosedFamily.IsUnion x.1 x.1 z.1 i j ∧ z.2 ≠ 0 ∧ IsGlued x x z j i ∧
          IsGlued x x ⟨z.1, -z.2⟩ i j := by
  obtain ⟨x, hx, h0⟩ := exists_disc_section (L := L) (K := K) d
  obtain ⟨z, i, j, h, g⟩ := (isCompatible_isUnion (K := K) (d := d) _ _ _ _).1 x x
  have h' : OpenClosedFamily.IsUnion x.1 x.1 z.1 j i :=
    { left := h.right
      right := h.left
      mem_range := fun b p => (h.mem_range b p).symm
      ne := fun b p q e => h.ne b q p e.symm
      incoming_left := fun k => k.elim (·.elim0) (·.elim0)
      incoming_right := fun k => k.elim (·.elim0) (·.elim0)
      outgoing_left := fun k => k.elim (·.elim0) (·.elim0)
      outgoing_right := fun k => k.elim (·.elim0) (·.elim0) }
  refine ⟨x, z, i, j, hx, h, ne_zero_of_glues h0 h0 g.glues, g,
    (isGlued_union_iff (z := ⟨z.1, -z.2⟩) h').2 ?_⟩
  have h := OpenClosedFamily.isUnion_toOpen_iff.2 h
  have key := glues_swap (x := x) (y := x) h.isPieces h.isPieces_left g.glues
  have hs : ((d * d).negOnePow : ℤ) • z.2 = -z.2 := by
    rw [Int.negOnePow_odd _ (hd.mul hd), Units.val_neg, Units.val_one, neg_smul, one_smul]
  exact (congrArg (fun s => TwistedSimplex.Glues x x (⟨z.1, s⟩ : TwistedSimplex _ 0 _) i j) hs).mp
    key

end Unions

section MayerVietoris

open RefinedNotions.DetGluing

/-- The Mayer–Vietoris sequence gives one isomorphism `det Σ₂ ⊗ det Σ₁ → det (Σ₂ ∘ Σ₁)`. -/
theorem existsUnique_mayerVietoris {X : OpenClosedFamily α.1 β.1 n} {Y : OpenClosedFamily β.1 γ.1 n}
    {Z : OpenClosedFamily α.1 γ.1 n} {i j} (h : OpenClosedFamily.IsComposite X Y Z i j) :
    ∃! φ : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart,
        IsMayerVietoris (totalMap h.left.1.1) (totalMap h.right.1.1) φ :=
  existsUnique_isMayerVietoris h

/-- After a rescaling of the line of each surface, this is the isomorphism by which sections over
composites are glued. -/
theorem isGlued_iff_mayerVietoris {X : OpenClosedFamily α.1 β.1 n} {Y : OpenClosedFamily β.1 γ.1 n}
    {Z : OpenClosedFamily α.1 γ.1 n} {i j} (h : OpenClosedFamily.IsComposite X Y Z i j)
    {φ : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart}
    (hφ : IsMayerVietoris (totalMap h.left.1.1) (totalMap h.right.1.1) φ)
    (s : X.detSections K d e) (t : Y.detSections K d e') (r : Z.detSections K d e'') :
    IsGlued (⟨X, s⟩ : TwistedSimplex (det K d α β) n e) (⟨Y, t⟩ : TwistedSimplex (det K d β γ) n e')
      (⟨Z, r⟩ : TwistedSimplex (det K d α γ) n e'') i j ↔
        φ (rescale t.1 ⊗ₜ rescale s.1) = rescale r.1 :=
  isGlued_iff_of_isMayerVietoris h hφ

/-- The two ways from `det Σ₃ ⊗ det Σ₂ ⊗ det Σ₁` to `det (Σ₃ ∘ Σ₂ ∘ Σ₁)` agree for the isomorphisms
that the Mayer–Vietoris sequences give. -/
theorem mayerVietoris_assoc {X : OpenClosedFamily α.1 β.1 n} {Y : OpenClosedFamily β.1 γ.1 n}
    {W : OpenClosedFamily γ.1 δ.1 n} {V : OpenClosedFamily α.1 γ.1 n}
    {U : OpenClosedFamily β.1 δ.1 n} {Z : OpenClosedFamily α.1 δ.1 n} {i j k l p q m}
    (h₁ : OpenClosedFamily.IsComposite X Y V i j) (h₂ : OpenClosedFamily.IsComposite V W Z k l)
    (h₃ : OpenClosedFamily.IsComposite Y W U p q)
    (h₄ : OpenClosedFamily.IsComposite X U Z (fun b => k b ∘ i b) m)
    (hp : ∀ b y, m b (p b y) = k b (j b y)) (hq : ∀ b w, m b (q b w) = l b w)
    {φ₁ : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d V.outgoingPart}
    {φ₂ : surfaceLine K d W.outgoingPart ⊗[K] surfaceLine K d V.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart}
    {φ₃ : surfaceLine K d W.outgoingPart ⊗[K] surfaceLine K d Y.outgoingPart ≃ₗ[K]
      surfaceLine K d U.outgoingPart}
    {φ₄ : surfaceLine K d U.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart}
    (H₁ : IsMayerVietoris (totalMap h₁.left.1.1) (totalMap h₁.right.1.1) φ₁)
    (H₂ : IsMayerVietoris (totalMap h₂.left.1.1) (totalMap h₂.right.1.1) φ₂)
    (H₃ : IsMayerVietoris (totalMap h₃.left.1.1) (totalMap h₃.right.1.1) φ₃)
    (H₄ : IsMayerVietoris (totalMap h₄.left.1.1) (totalMap h₄.right.1.1) φ₄) (w y x) :
    φ₂ (w ⊗ₜ φ₁ (y ⊗ₜ x)) = φ₄ (φ₃ (w ⊗ₜ y) ⊗ₜ x) :=
  IsMayerVietoris.assoc h₁ h₂ h₃ h₄ hp hq H₁ H₂ H₃ H₄ w y x

/-- The sum of the cohomology groups gives one isomorphism `det Σ₁ ⊗ det Σ₂ → det (Σ₁ ∐ Σ₂)`. -/
theorem existsUnique_directSum {X : OpenClosedFamily α.1 α'.1 n} {Y : OpenClosedFamily β.1 β'.1 n}
    {Z : OpenClosedFamily (α.union β).1 (α'.union β').1 n} {i j}
    (h : OpenClosedFamily.IsUnion X Y Z i j) :
    ∃! φ : surfaceLine K d X.outgoingPart ⊗[K] surfaceLine K d Y.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart, IsDirectSum (totalMap h.right.1.1) (totalMap h.left.1.1) φ :=
  existsUnique_isDirectSum h

/-- After the same rescaling, this is the isomorphism by which sections over disjoint unions are
glued. -/
theorem isGlued_iff_directSum {X : OpenClosedFamily α.1 α'.1 n} {Y : OpenClosedFamily β.1 β'.1 n}
    {Z : OpenClosedFamily (β.union α).1 (β'.union α').1 n} {i j}
    (h : OpenClosedFamily.IsUnion Y X Z j i)
    {φ : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart}
    (hφ : IsDirectSum (totalMap h.right.1.1) (totalMap h.left.1.1) φ)
    (s : X.detSections K d e) (t : Y.detSections K d e') (r : Z.detSections K d e'') :
    IsGlued (⟨X, s⟩ : TwistedSimplex (det K d α α') n e)
      (⟨Y, t⟩ : TwistedSimplex (det K d β β') n e')
      (⟨Z, r⟩ : TwistedSimplex (det K d (β.union α) (β'.union α')) n e'') i j ↔
        φ (rescale t.1 ⊗ₜ rescale s.1) = rescale r.1 :=
  isGlued_iff_of_isDirectSum h hφ

end MayerVietoris

section Order

/-- The section of degree `e` times the sign `(-1) ^ (e * (e - 1) / 2)`. -/
noncomputable def rescale (x : TwistedSimplex (det K d α α') n e) :
    TwistedSimplex (det K d α α') n e :=
  ⟨x.1, ((e * (e - 1) / 2).negOnePow : ℤ) • x.2⟩

theorem negOnePow_rescale (a b : ℤ) :
    (a * (a - 1) / 2).negOnePow * (b * (b - 1) / 2).negOnePow =
      ((b + a) * (b + a - 1) / 2).negOnePow * (b * a).negOnePow := by
  obtain ⟨k, hk⟩ := even_iff_two_dvd.1 (Int.even_mul_pred_self a)
  obtain ⟨l, hl⟩ := even_iff_two_dvd.1 (Int.even_mul_pred_self b)
  have h : (b + a) * (b + a - 1) = 2 * (k + l + b * a) := by linear_combination hk + hl
  rw [hk, hl, h, Int.mul_ediv_cancel_left _ two_ne_zero, Int.mul_ediv_cancel_left _ two_ne_zero,
    Int.mul_ediv_cancel_left _ two_ne_zero, Int.negOnePow_add _ (b * a), mul_assoc,
    Int.units_mul_self, mul_one, Int.negOnePow_add]

/-- The order of the two sections does not matter: the sign `(-1) ^ (e * e')` of their exchange is
that of a rescaling. -/
theorem isGlued_rescale {x : TwistedSimplex (det K d α α') n e}
    {y : TwistedSimplex (det K d β β') n e'} {z : TwistedSimplex (det K d γ δ) n (e' + e)} {i j}
    (h : IsGlued x y z i j) :
    IsGlued (rescale x) (rescale y) (rescale ⟨z.1, ((e' * e).negOnePow : ℤ) • z.2⟩) i j := by
  have key {M N P : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module K M]
      [Module K N] [Module K P] (φ : N ⊗[K] M ≃ₗ[K] P) {s : M} {t : N} {u : P}
      (h : φ (t ⊗ₜ s) = u) : φ ((((e' * (e' - 1) / 2).negOnePow : ℤ) • t) ⊗ₜ
        (((e * (e - 1) / 2).negOnePow : ℤ) • s)) = (((e' + e) * (e' + e - 1) / 2).negOnePow : ℤ) •
          ((e' * e).negOnePow : ℤ) • u := by
    rw [smul_smul, ← Units.val_mul, ← negOnePow_rescale, Units.val_mul, mul_smul, ← h, ← map_zsmul,
      ← map_zsmul]
    exact congrArg φ ((map_zsmul (mk K N M _) _ s).trans (by simp only [mk_apply, smul_tmul']))
  cases h with
  | composite h hz => exact .composite h (key _ hz)
  | union h hz => exact .union h (key _ hz)

end Order

section Determinants

open RefinedNotions.DeterminantSequence

/-- The section of a composite is the image of the product under the isomorphism of lines. -/
theorem isGlued_composite_iff_lineEquiv {x : TwistedSimplex (det K d α β) n e}
    {y : TwistedSimplex (det K d β γ) n e'} {z : TwistedSimplex (det K d α γ) n e''} {i j}
    (h : OpenClosedFamily.IsComposite x.1 y.1 z.1 i j) :
    IsGlued x y z i j ↔
      h.lineEquiv K d ((y.2 : y.1.detSections K d e').1 ⊗ₜ (x.2 : x.1.detSections K d e).1) =
        (z.2 : z.1.detSections K d e'').1 :=
  ⟨fun H => x.exists_line_eq.elim fun _ ho => ho.elim fun _ hr => y.exists_line_eq.elim fun _ ho' =>
      ho'.elim fun _ hr' => (exists_line_eq_of_glues H.glues hr hr').elim fun _ H' =>
        z.1.relativeEquiv.injective ((h.relativeEquiv_lineEquiv H'.1 hr hr').trans H'.2.symm),
    .composite h⟩

/-- **Agreement with the source** for composites.  The exact cohomology sequence of the composite
surfaces has a determinant, an isomorphism of lines.  The simplex `z` is glued from `x` and `y` if
its section is the image of the product of theirs under the power `d` of this isomorphism. -/
theorem isGlued_composite_iff_isDeterminant {x : TwistedSimplex (det K d α β) n e}
    {y : TwistedSimplex (det K d β γ) n e'} {z : TwistedSimplex (det K d α γ) n e''} {i j}
    (h : OpenClosedFamily.IsComposite x.1 y.1 z.1 i j) :
    IsGlued x y z i j ↔
      ∃ φ : surfaceLine K d y.1.outgoingPart ⊗[K] surfaceLine K d x.1.outgoingPart ≃ₗ[K]
          surfaceLine K d z.1.outgoingPart,
        IsDeterminant (OpenClosedFamily.isComposite_toOpen_iff.2 h).isPairGluing φ ∧
          φ ((y.2 : y.1.detSections K d e').1 ⊗ₜ (x.2 : x.1.detSections K d e).1) =
            (z.2 : z.1.detSections K d e'').1 := by
  refine (isGlued_composite_iff_lineEquiv h).trans ⟨fun hz => ?_, fun H => ?_⟩
  · exact Exists.intro (h.lineEquiv K d) (And.intro (isDeterminant_composite K d h) hz)
  · exact H.elim fun φ hφ => (LinearEquiv.congr_fun ((h.existsUnique_isGluing K d).unique
      (h.existsUnique_isGluing K d).choose_spec.1 ((isGluing_iff _ x.1.nonempty_res.some
        y.1.nonempty_res.some z.1.nonempty_res.some).2 hφ.1)) _).trans hφ.2

/-- **Agreement with the sequence of the source** for composites.  The Mayer–Vietoris sequence of
the composite surfaces has a determinant, an isomorphism of lines.  The simplex `z` is glued from
`x` and `y` if its section is the image of the product of theirs under the power `d` of it. -/
theorem isGlued_composite_iff_isMayerVietoris {x : TwistedSimplex (det K d α β) n e}
    {y : TwistedSimplex (det K d β γ) n e'} {z : TwistedSimplex (det K d α γ) n e''} {i j}
    (h : OpenClosedFamily.IsComposite x.1 y.1 z.1 i j) :
    IsGlued x y z i j ↔
      ∃ φ : surfaceLine K d y.1.outgoingPart ⊗[K] surfaceLine K d x.1.outgoingPart ≃ₗ[K]
          surfaceLine K d z.1.outgoingPart,
        IsMayerVietoris (isPairGluing_composite h) (isPairGluing_part h) φ ∧
          φ ((y.2 : y.1.detSections K d e').1 ⊗ₜ (x.2 : x.1.detSections K d e).1) =
            (z.2 : z.1.detSections K d e'').1 :=
  (isGlued_composite_iff_lineEquiv h).trans
    ⟨fun hz => ⟨_, isMayerVietoris_composite K d h, hz⟩, fun H => H.elim fun _ hφ =>
      (LinearEquiv.congr_fun ((isMayerVietoris_iff h).1 hφ.1) _).symm.trans hφ.2⟩

/-- The section of a disjoint union is the image of the product under the isomorphism of lines. -/
theorem isGlued_union_iff_lineEquiv {x : TwistedSimplex (det K d α α') n e}
    {y : TwistedSimplex (det K d β β') n e'}
    {z : TwistedSimplex (det K d (β.union α) (β'.union α')) n e''} {i j}
    (h : OpenClosedFamily.IsUnion y.1 x.1 z.1 j i) :
    IsGlued x y z i j ↔
      h.lineEquiv K d ((y.2 : y.1.detSections K d e').1 ⊗ₜ (x.2 : x.1.detSections K d e).1) =
        (z.2 : z.1.detSections K d e'').1 :=
  ⟨fun H => x.exists_line_eq.elim fun _ ho => ho.elim fun _ hr => y.exists_line_eq.elim fun _ ho' =>
      ho'.elim fun _ hr' => (exists_line_eq_of_glues H.glues hr hr').elim fun _ H' =>
        z.1.relativeEquiv.injective ((h.relativeEquiv_lineEquiv H'.1 hr hr').trans H'.2.symm),
    .union h⟩

/-- **Agreement with the source** for disjoint unions. -/
theorem isGlued_union_iff_isDeterminant {x : TwistedSimplex (det K d α α') n e}
    {y : TwistedSimplex (det K d β β') n e'}
    {z : TwistedSimplex (det K d (β.union α) (β'.union α')) n e''} {i j}
    (h : OpenClosedFamily.IsUnion y.1 x.1 z.1 j i) :
    IsGlued x y z i j ↔
      ∃ φ : surfaceLine K d y.1.outgoingPart ⊗[K] surfaceLine K d x.1.outgoingPart ≃ₗ[K]
          surfaceLine K d z.1.outgoingPart,
        IsDeterminant (OpenClosedFamily.isUnion_toOpen_iff.2 h).isPairGluing φ ∧
          φ ((y.2 : y.1.detSections K d e').1 ⊗ₜ (x.2 : x.1.detSections K d e).1) =
            (z.2 : z.1.detSections K d e'').1 := by
  refine (isGlued_union_iff_lineEquiv h).trans ⟨fun hz => ?_, fun H => ?_⟩
  · exact Exists.intro (h.lineEquiv K d) (And.intro (isDeterminant_union K d h) hz)
  · exact H.elim fun φ hφ => (LinearEquiv.congr_fun ((h.existsUnique_isGluing K d).unique
      (h.existsUnique_isGluing K d).choose_spec.1 ((isGluing_iff _ x.1.nonempty_res.some
        y.1.nonempty_res.some z.1.nonempty_res.some).2 hφ.1)) _).trans hφ.2

end Determinants

end StatementNotions.OpenModuli.SurfaceChainsSanity
