import Canon.Published3.Hyperbolic.CuspidalMaps
import Canon.Hyperbolic.CuspCompactification.Sanity
import Canon.Lemmas.Hyperbolic.StructureTransport

/-!
# Tests of the maps between hyperbolic manifolds with their cusp points

* a Möbius transformation `g` induces the only continuous extension of the isometry `g`; the maps of
  a product are composites, and for the conjugate group the map is a homeomorphism;
* for a group of orientation-preserving isometries the orbits of its elements are the points of the
  cusp compactification;
* values for the Picard group;
* the canonical map to the cusp compactification is an open embedding that misses exactly the added
  points, and a homeomorphism when there are none; a manifold with six cusps.
-/

namespace Published3.CuspidalMapsSanity

open Hyperbolic hiding translation
open Filter
open CuspCompactificationSanity hiding moebiusAtInfinity_mul

open scoped MatrixGroups OnePoint

variable {Γ Γ' Γ'' : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- An element of a group conjugates the group into itself. -/
theorem conj_mem {g : SL(2, ℂ)} (hg : moebius g ∈ Γ) :
    ∀ γ ∈ Γ, moebius g * γ * (moebius g)⁻¹ ∈ Γ :=
  fun _ hγ => Γ.mul_mem (Γ.mul_mem hg hγ) (Γ.inv_mem hg)

/-- Property. The identity matrix induces the identity. -/
theorem cuspidalMap_one (h : ∀ γ ∈ Γ, moebius 1 * γ * (moebius 1)⁻¹ ∈ Γ) (x : CuspidalHalfSpace Γ) :
    cuspidalMap 1 h x = x := by
  rcases eq_ofPoint_or_ofCusp x with ⟨y, rfl⟩ | ⟨p, rfl⟩
  · exact congrArg CuspidalHalfSpace.ofPoint (by rw [map_one]; rfl)
  · exact congrArg CuspidalHalfSpace.ofCusp (Subtype.ext (by simp [moebiusAtInfinity]))

/-- Property. The map of a product of matrices is the composite of their maps. -/
theorem cuspidalMap_mul {g k : SL(2, ℂ)} (hg : ∀ γ ∈ Γ', moebius g * γ * (moebius g)⁻¹ ∈ Γ'')
    (hk : ∀ γ ∈ Γ, moebius k * γ * (moebius k)⁻¹ ∈ Γ')
    (h : ∀ γ ∈ Γ, moebius (g * k) * γ * (moebius (g * k))⁻¹ ∈ Γ'') (x : CuspidalHalfSpace Γ) :
    cuspidalMap (g * k) h x = cuspidalMap g hg (cuspidalMap k hk x) := by
  rcases eq_ofPoint_or_ofCusp x with ⟨y, rfl⟩ | ⟨p, rfl⟩
  · exact congrArg CuspidalHalfSpace.ofPoint (by rw [map_mul]; rfl)
  · exact congrArg CuspidalHalfSpace.ofCusp (Subtype.ext (moebiusAtInfinity_mul g k p.1))

/-- Hyperbolic space is dense in the space with the parabolic fixed points. -/
theorem denseRange_ofPoint : DenseRange (CuspidalHalfSpace.ofPoint (Γ := Γ)) := by
  intro x
  rcases eq_ofPoint_or_ofCusp x with ⟨y, rfl⟩ | ⟨p, rfl⟩
  · exact subset_closure ⟨y, rfl⟩
  · have hg : ∃ g : SL(2, ℂ), moebiusAtInfinity g ∞ = p.1 := by
      rcases p.1 with _ | z
      · exact ⟨1, by simp [moebiusAtInfinity]; rfl⟩
      · refine ⟨translation z * inversion, ?_⟩
        rw [moebiusAtInfinity_mul, (moebiusAtInfinity_values 0 0).2.2.1,
          (moebiusAtInfinity_values z 0).2.1, zero_add]
        rfl
    obtain ⟨g, hg⟩ := hg
    refine mem_closure_iff.2 fun U hU hp => ?_
    obtain ⟨R, hR⟩ := exists_height_subset_of_isOpen_at g p hg hU hp
    exact ⟨_, hR (UpperHalfSpace.mk 0 (max R 0 + 1) (by positivity))
      (by simp; linarith [le_max_left R 0]), _, rfl⟩

/-- Property. The map is the only continuous extension of the isometry `g` to the spaces with the
parabolic fixed points. -/
theorem eq_cuspidalMap {g : SL(2, ℂ)} (h : ∀ γ ∈ Γ, moebius g * γ * (moebius g)⁻¹ ∈ Γ')
    {f : CuspidalHalfSpace Γ → CuspidalHalfSpace Γ'} (hf : Continuous f)
    (hfg : ∀ x, f (CuspidalHalfSpace.ofPoint x) = CuspidalHalfSpace.ofPoint (moebius g x)) :
    f = cuspidalMap g h :=
  denseRange_ofPoint.equalizer hf (cuspidalMap g h).continuous (funext hfg)

/-- Property. For the conjugate group the map is a homeomorphism. -/
theorem exists_homeomorph_conj (g : SL(2, ℂ))
    (h : ∀ γ ∈ Γ, moebius g * γ * (moebius g)⁻¹ ∈ Γ.map (MulAut.conj (moebius g)).toMonoidHom) :
    ∃ e : CuspidalHalfSpace Γ ≃ₜ CuspidalHalfSpace (Γ.map (MulAut.conj (moebius g)).toMonoidHom),
      ∀ x, e x = cuspidalMap g h x := by
  have h' : ∀ γ ∈ Γ.map (MulAut.conj (moebius g)).toMonoidHom,
      moebius g⁻¹ * γ * (moebius g⁻¹)⁻¹ ∈ Γ := by
    rintro _ ⟨γ, hγ, rfl⟩
    simpa [mul_assoc] using hγ
  refine ⟨⟨⟨cuspidalMap g h, cuspidalMap g⁻¹ h', fun x => ?_, fun x => ?_⟩,
    (cuspidalMap g h).continuous, (cuspidalMap g⁻¹ h').continuous⟩, fun _ => rfl⟩
  · rw [← cuspidalMap_mul h' h (by simp)]
    simp only [inv_mul_cancel]
    exact cuspidalMap_one _ x
  · rw [← cuspidalMap_mul h h' (by simp)]
    simp only [mul_inv_cancel]
    exact cuspidalMap_one _ x

/-- Property. For a group of orientation-preserving isometries the orbits of these maps are the
points of the cusp compactification. -/
theorem mk_eq_mk_iff (hΓ : Γ ≤ orientationPreserving) (x y : CuspidalHalfSpace Γ) :
    CuspCompactification.mk x = CuspCompactification.mk y ↔
      ∃ (g : SL(2, ℂ)) (hg : moebius g ∈ Γ), cuspidalMap g (conj_mem hg) x = y := by
  refine (orbitRel_equivalence.quot_mk_eq_iff x y).trans ?_
  rcases eq_ofPoint_or_ofCusp x with ⟨x, rfl⟩ | ⟨p, rfl⟩ <;>
    rcases eq_ofPoint_or_ofCusp y with ⟨y, rfl⟩ | ⟨q, rfl⟩
  · constructor
    · rintro ⟨γ, hγ, rfl⟩
      obtain ⟨g, rfl⟩ := hΓ hγ
      exact ⟨g, hγ, rfl⟩
    · rintro ⟨g, hg, h⟩
      exact ⟨_, hg, Sum.inl_injective h⟩
  · exact ⟨fun h => h.elim, fun ⟨_, _, h⟩ => (nomatch h)⟩
  · exact ⟨fun h => h.elim, fun ⟨_, _, h⟩ => (nomatch h)⟩
  · constructor
    · rintro ⟨g, hg, h⟩
      exact ⟨g, hg, congrArg CuspidalHalfSpace.ofCusp (Subtype.ext h)⟩
    · rintro ⟨g, hg, h⟩
      exact ⟨g, hg, congrArg Subtype.val (Sum.inr_injective h)⟩

/-- Value. In the Picard group the map `z ↦ -1/z` exchanges the parabolic fixed points `∞` and `0`,
and the translation by `1` fixes `∞` and moves `0`. -/
theorem cuspidalMap_picard :
    cuspidalMap inversion (conj_mem mem_picard.2.2)
        (CuspidalHalfSpace.ofCusp ⟨∞, isParabolicFixedPoint_picard_infty⟩) =
      CuspidalHalfSpace.ofCusp ⟨_, isParabolicFixedPoint_picard_zero⟩ ∧
    cuspidalMap (translation 1) (conj_mem mem_picard.1)
        (CuspidalHalfSpace.ofCusp ⟨∞, isParabolicFixedPoint_picard_infty⟩) =
      CuspidalHalfSpace.ofCusp ⟨∞, isParabolicFixedPoint_picard_infty⟩ ∧
    cuspidalMap (translation 1) (conj_mem mem_picard.1)
        (CuspidalHalfSpace.ofCusp ⟨_, isParabolicFixedPoint_picard_zero⟩) ≠
      CuspidalHalfSpace.ofCusp ⟨_, isParabolicFixedPoint_picard_zero⟩ := by
  refine ⟨congrArg CuspidalHalfSpace.ofCusp (Subtype.ext (moebiusAtInfinity_values 0 0).2.2.1),
    congrArg CuspidalHalfSpace.ofCusp (Subtype.ext (moebiusAtInfinity_values 1 0).1), fun h => ?_⟩
  have h' := (moebiusAtInfinity_values 1 0).2.1.symm.trans
    (congrArg Subtype.val (Sum.inr_injective h))
  simp at h'

/-- The matrix of the translation by `1`. -/
def translationOne : SL(2, ℂ) :=
  ⟨!![1, 1; 0, 1], by simp⟩

/-- Value. For the group of all isometries the translation by `1` sends the point `(0, 1)` of
hyperbolic space to `(1, 1)`. -/
theorem cuspidalMap_top_ofPoint :
    cuspidalMap (Γ := ⊤) (Γ' := ⊤) translationOne (fun _ _ => Subgroup.mem_top _)
        (CuspidalHalfSpace.ofPoint (UpperHalfSpace.mk 0 1 one_pos)) =
      CuspidalHalfSpace.ofPoint (UpperHalfSpace.mk 1 1 one_pos) := by
  refine congrArg CuspidalHalfSpace.ofPoint (UpperHalfSpace.ext ?_ ?_)
  · show (poincareExtension translationOne _).z = _
    simp [poincareExtension, translationOne]
  · show (poincareExtension translationOne _).t = _
    simp [poincareExtension, translationOne]

/-! ### The map to the cusp compactification -/

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- Property. The image of the orbit of a point of hyperbolic space is the class of that point. -/
theorem toCuspCompactification_proj (p : UpperHalfSpace) :
    toCuspCompactification S (S.proj p) =
      CuspCompactification.mk (CuspidalHalfSpace.ofPoint p) := by
  simp [toCuspCompactification, CompleteStructure.proj]

/-- Property. The canonical map embeds the manifold as an open subspace. -/
theorem isOpenEmbedding_toCuspCompactification :
    Topology.IsOpenEmbedding (toCuspCompactification S) := by
  have hsurj := S.proj_isQuotientCoveringMap.surjective
  have hinj {p q : UpperHalfSpace} (h : CuspCompactification.mk (CuspidalHalfSpace.ofPoint p) =
      CuspCompactification.mk (CuspidalHalfSpace.ofPoint (Γ := S.Γ) q)) : S.proj p = S.proj q := by
    obtain ⟨γ, hγ, rfl⟩ := (mk_ofPoint_eq_iff p q).1 h
    exact congrArg S.homeomorph.symm (Quotient.sound ⟨⟨γ, hγ⟩⁻¹, γ.symm_apply_apply p⟩)
  refine .of_continuous_injective_isOpenMap (toCuspCompactification S).continuous ?_ fun U hU => ?_
  · intro x y h
    obtain ⟨p, rfl⟩ := hsurj x
    obtain ⟨q, rfl⟩ := hsurj y
    rw [toCuspCompactification_proj, toCuspCompactification_proj] at h
    exact hinj h
  · have e : CuspCompactification.mk ⁻¹' (toCuspCompactification S '' U) =
        CuspidalHalfSpace.ofPoint '' (S.proj ⁻¹' U) := by
      ext z
      constructor
      · rintro ⟨x, hx, h⟩
        obtain ⟨p, rfl⟩ := hsurj x
        rw [toCuspCompactification_proj] at h
        rcases eq_ofPoint_or_ofCusp z with ⟨q, rfl⟩ | ⟨q, rfl⟩
        · exact ⟨q, by rwa [Set.mem_preimage, ← hinj h], rfl⟩
        · exact ((mk_ofCusp_eq_iff p q q).1 h.symm).elim
      · rintro ⟨p, hp, rfl⟩
        exact ⟨_, hp, toCuspCompactification_proj S p⟩
    refine isQuotientMap_quot_mk.isOpen_preimage.1 (e ▸ ?_)
    exact ofPoint_continuous_and_open.2 _
      (hU.preimage S.proj_isQuotientCoveringMap.continuous)

/-- Property. The points outside the manifold are the classes of the parabolic fixed points. -/
theorem notMem_range_toCuspCompactification_iff (y : CuspCompactification S.Γ) :
    y ∉ Set.range (toCuspCompactification S) ↔
      ∃ p, y = CuspCompactification.mk (CuspidalHalfSpace.ofCusp p) := by
  constructor
  · intro h
    obtain ⟨x, rfl⟩ := mk_surjective y
    rcases eq_ofPoint_or_ofCusp x with ⟨q, rfl⟩ | ⟨p, rfl⟩
    · exact (h ⟨_, toCuspCompactification_proj S q⟩).elim
    · exact ⟨p, rfl⟩
  · rintro ⟨p, rfl⟩ ⟨x, hx⟩
    obtain ⟨q, rfl⟩ := S.proj_isQuotientCoveringMap.surjective x
    rw [toCuspCompactification_proj] at hx
    exact (mk_ofCusp_eq_iff q p p).1 hx.symm

/-- Property. When no parabolic element fixes a point at infinity, as for a closed manifold, the map
is a homeomorphism: no point is added. -/
theorem isHomeomorph_toCuspCompactification (h : ∀ p, ¬ IsParabolicFixedPoint S.Γ p) :
    IsHomeomorph (toCuspCompactification S) := by
  have hS := isOpenEmbedding_toCuspCompactification S
  refine ⟨hS.continuous, hS.isOpenMap, hS.injective, fun y => ?_⟩
  by_contra hy
  obtain ⟨p, -⟩ := (notMem_range_toCuspCompactification_iff S y).1 hy
  exact h p.1 p.2

/-- Example. The manifold of the congruence subgroup of level `2 + i` of the Picard group has six
cusps: exactly six points of its compactification lie outside the manifold. -/
theorem toCuspCompactification_picardModel :
    ∃ c : Fin 6 → CuspCompactification picardModel.Γ, Function.Injective c ∧
      Set.range c = (Set.range (toCuspCompactification picardModel))ᶜ := by
  obtain ⟨-, ⟨c, hc, hr⟩, -⟩ := picardModel_six_added_points
  refine ⟨c, hc, hr.trans (congrArg (fun f => (Set.range f)ᶜ) (funext fun x => ?_))⟩
  obtain ⟨p, rfl⟩ := picardModel.proj_isQuotientCoveringMap.surjective x
  rw [toCuspCompactification_proj, CompleteStructure.toCompactification_proj]

/-- Non-example. The image of the manifold is not the whole compactification when there is a
cusp. -/
theorem not_surjective_toCuspCompactification_picardModel :
    ¬ Function.Surjective (toCuspCompactification picardModel) := by
  obtain ⟨c, -, hr⟩ := toCuspCompactification_picardModel
  intro h
  have h0 : c 0 ∈ (Set.range (toCuspCompactification picardModel))ᶜ := hr ▸ Set.mem_range_self 0
  exact h0 (h _)

/-- Value. For that manifold the points `(0, 1)` and `(0, 2)` of hyperbolic space give different
points of the compactification. -/
theorem toCuspCompactification_picardModel_ne :
    toCuspCompactification picardModel (picardModel.proj (UpperHalfSpace.mk 0 1 one_pos)) ≠
      toCuspCompactification picardModel (picardModel.proj (UpperHalfSpace.mk 0 2 two_pos)) := by
  intro h
  rw [toCuspCompactification_proj, toCuspCompactification_proj, mk_ofPoint_eq_iff] at h
  obtain ⟨γ, hγ, h⟩ := h
  obtain ⟨A, -, rfl⟩ := (Picard.mem_isomGamma_iff γ).1 hγ
  have ht : (poincareExtension (Matrix.SpecialLinearGroup.map GaussianInt.toComplex A)
    (UpperHalfSpace.mk 0 1 one_pos)).t = 2 := congrArg UpperHalfSpace.t h
  have ht' : (Complex.normSq (GaussianInt.toComplex (A 1 1)) +
      Complex.normSq (GaussianInt.toComplex (A 1 0)))⁻¹ = 2 := by
    simpa [poincareExtension] using ht
  rw [← GaussianInt.intCast_real_norm, ← GaussianInt.intCast_real_norm, inv_eq_iff_eq_inv] at ht'
  have h2 : 2 * ((A 1 1).norm + (A 1 0).norm) = 1 := by
    exact_mod_cast (by rw [ht']; norm_num :
      2 * (((A 1 1).norm : ℝ) + ((A 1 0).norm : ℝ)) = 1)
  omega

end Published3.CuspidalMapsSanity
